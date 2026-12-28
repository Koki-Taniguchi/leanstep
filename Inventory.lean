import LeanStep

/-!
Prints which functions of the spec change a state without being compared.

    lake env lean --run Inventory.lean '["compared", ...]' Module ...
-/

open Lean Meta LeanStep

structure Found where
  module : Name
  name : Name
  line : Nat
  /-- The types that list operations. A step function has one. -/
  operations : Array Name
  /-- The types in its arguments. -/
  mentions : Array Name
  /-- Whether something besides states goes in. -/
  takes : Bool
  /-- The structure that holds the state. -/
  holder : Name
  /-- What the function uses. -/
  helpers : NameSet
  /-- The types that the holder consists of. -/
  parts : NameSet
  state : String
  result : String
  /-- The function as an operation: a constructor, and its case in a step function. -/
  constructor : String
  case : String
  deriving Inhabited

/-- The functions of a module that change a state, in the order of the source. -/
def find (module : Name) : MetaM (Array Found) := do
  let env ← getEnv
  let some idx := env.getModuleIdx? module | throwError "{module} is not built"
  let found ← env.header.moduleData[idx.toNat]!.constants.filterMapM fun c => withChange c fun f => do
    let state ← inferType f.state
    let types ← f.args.mapM (inferType ·)
    let mut fields := ""
    let mut names := ""
    let mut call := ""
    for x in f.args, t in types, i in [1:f.args.size + 1] do
      if x == f.state then
        call := call ++ " s"
      else
        let n ← x.fvarId!.getUserName
        let n := if n.hasMacroScopes || n == `s then Name.mkSimple s!"a{i}" else n
        fields := fields ++ s!" ({n} : {← ppExpr t})"
        names := names ++ s!" {n}"
        call := call ++ s!" {n}"
    let short := Name.mkSimple c.name.getString!
    return {
      module, name := c.name, operations := f.operations
      line := ((← findDeclarationRanges? c.name).map (·.range.pos.line)).getD 0
      mentions := types.flatMap (·.getUsedConstants)
      takes := ← types.anyM fun t => return !(← isDefEq t state)
      holder := f.holder.getD .anonymous
      helpers := (uses env [c.name]).erase c.name
      parts := f.holder.elim {} fun h => (uses env [h]).erase h
      state := toString (← ppExpr state), result := toString (← ppExpr f.result)
      constructor := s!"  | {short}{fields}"
      case := s!"  | .{short}{names} => {c.name}{call}" }
  return found.qsort (·.line < ·.line)

def run (env : Environment) (x : MetaM α) : IO α := do
  return (← (x.run' : CoreM α).toIO {fileName := "", fileMap := default} {env}).1

/-- The functions that `Main.lean` gives to `notCompared`. -/
def excused (env : Environment) : List Name := Id.run do
  let some idx := env.getModuleIdx? `LeanStepMain | return []
  env.header.moduleData[idx.toNat]!.constants.toList.flatMap fun c =>
    match c.value? with
    | some v => if v.isAppOfArity ``notCompared 3 then v.appArg!.getUsedConstants.toList else []
    | none => []

/-- Shows the functions as operations of one step function. -/
def proposal (fs : Array Found) (step : Option Found) : String :=
  let f := fs[0]!
  let lines (g : Found → String) := "\n".intercalate (fs.map g).toList
  let names := ", ".intercalate (fs.map (toString ·.name)).toList
  let modules := ", ".intercalate (fs.toList.map (toString ·.module)).eraseDups
  let intro := s!"{modules}: {f.state} is changed by {names}"
  match step with
  | some step => s!"{intro}, outside of its step function {step.name}. \
      Make them operations of it:\n\n{lines (·.constructor)}\n\n{lines (·.case)}\n"
  | none =>
    let name := f.holder.getString!
    let (result, one) := if fs.all (·.result == f.result) then (f.result, "") else
      (s!"{f.state} × Answer", ", with one type for their answers")
    s!"{intro}, but no type lists these operations, so nothing can tell whether a test tried them all. \
      Make them one step function{one}:\n\ninductive {name}Event where\n{lines (·.constructor)}\n\n\
      def {name}.step (s : {f.state}) : {name}Event → {result}\n{lines (·.case)}\n"

def main : List String → IO Unit
  | [] => throw (.userError "which functions were compared?")
  | compared :: modules => do
    initSearchPath (← findSysroot)
    let compared : List String ← IO.ofExcept (Json.parse compared >>= fromJson?)
    let mut env ← importModules #[{module := `LeanStepMain}] {}
    let excused := excused env
    let mut found := #[]
    -- The last module of a library imports the others.
    for m in modules.reverse.map String.toName do
      if (env.getModuleIdx? m).isNone then env ← importModules #[{module := m}] {}
      found := (← run env (find m)) ++ found
    let (steps, others) := found.partition (!·.operations.isEmpty)
    -- A function that takes the events of a step function only repeats it.
    let others := others.filter fun f => !f.mentions.any (steps.flatMap (·.operations)).contains
    -- What a function uses goes with it.
    let left (f : Found) (users : Array Found) :=
      !compared.contains (toString f.name) && !excused.contains f.name && !users.any (·.helpers.contains f.name)
    let missing := (steps.filter fun f => left f steps).map fun f =>
      s!"{f.module}: no test compares the step function {f.name}\n"
    let mut groups : Array (Array Found) := #[]
    for f in others do
      -- What changes a part of a larger state is not a step of its own.
      if !left f found || found.any (·.parts.contains f.holder) then continue
      match groups.findIdx? (·[0]!.state == f.state) with
      | some i => groups := groups.modify i (·.push f)
      | none => groups := groups.push #[f]
    -- One function without arguments is more likely to normalize a value.
    let loose := (groups.filter fun g => g.size > 1 || g[0]!.takes).map fun g => proposal g (steps.find? (·.holder == g[0]!.holder))
    unless missing.isEmpty && loose.isEmpty do
      (missing ++ loose).forM (IO.println ·)
      IO.println "Compare a step function with LeanStep.serve in Main.lean and leanstep.Start in a test. \
        If a function does not have to be compared, say why in Main.lean:\n\n\
        def skipped := LeanStep.notCompared \"why\" @functionName"
