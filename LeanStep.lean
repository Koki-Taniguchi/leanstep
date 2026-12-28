import Lean.Data.Json
import Lean.Elab.Deriving.FromToJson
import Lean.Elab.Tactic

/-!
Turns a step function into a program that a Go test can ask. The step
function is the one the theorems are about, so Go is compared with what was
proved.
-/

namespace LeanStep

open Lean Meta

/-- Whether `n` comes from the project, not from Lean. -/
def isOwn (env : Environment) (n : Name) : Bool :=
  (env.getModuleIdxFor? n).all fun i =>
    env.header.moduleNames[i.toNat]!.getRoot ∉ [`Init, `Std, `Lean, `Lake, `LeanStep]

/-- `roots` with the definitions and types of the project that they use. -/
partial def uses (env : Environment) (roots : List Name) (seen : NameSet := {}) : NameSet :=
  match roots with
  | [] => seen
  | n :: rest =>
    if seen.contains n || !isOwn env n then uses env rest seen else
    let next := match env.find? n with
      | some (.defnInfo d) => d.value.getUsedConstants.toList
      | some (.inductInfo i) => i.ctors
      | some (.ctorInfo c) => c.type.getUsedConstants.toList
      | _ => []
    uses env (next ++ rest) (seen.insert n)

/-- The data type of the project behind `t`. -/
def ownType? (t : Expr) : MetaM (Option InductiveVal) := do
  let .const n _ := (← whnfR t).getAppFn | return none
  let some (.inductInfo i) := (← getEnv).find? n | return none
  return if isOwn (← getEnv) n && !isClass (← getEnv) n && !(← isProp t) then some i else none

/-- `t` and the types it wraps in a pair, an `Option` or an `Except`. -/
partial def parts (t : Expr) : MetaM (List Expr) := do
  let t ← whnfR t
  match t.getAppFnArgs with
  | (``Prod, #[a, b]) => return t :: (← parts a) ++ (← parts b)
  | (``Option, #[a]) | (``Except, #[_, a]) => return t :: (← parts a)
  | _ => return [t]

/-- A function that takes a state and returns the next one. -/
structure Change where
  args : Array Expr
  /-- The argument that is the state. -/
  state : Expr
  /-- The structure that holds the state, if it is one of the project. -/
  holder : Option Name
  result : Expr
  /-- The types of the arguments that list operations. -/
  operations : Array Name

/-- Runs `k` if `c` is such a function. Without a type that lists operations,
only a structure of the project counts as a state: anything else could be a
function on plain values. -/
def withChange (c : ConstantInfo) (k : Change → MetaM α) : MetaM (Option α) := do
  let .defnInfo d := c | return none
  let env ← getEnv
  if d.name.isInternalDetail || isAuxRecursor env d.name || isNoConfusion env d.name || (← isMatcher d.name) then
    return none
  forallTelescopeReducing d.type fun xs result => do
    let args ← xs.filterM fun x => return (← x.fvarId!.getBinderInfo).isExplicit
    let results ← parts result
    let whole := match results with
      | r :: a :: _ => if r.isAppOf ``Prod then a else r
      | rs => rs.head!
    for x in args do
      let t ← inferType x
      let wrapped ← parts t
      let shared ← results.filterM fun r => wrapped.anyM (isDefEq r)
      let holder := (← shared.filterMapM ownType?).find? fun i => isStructure env i.name
      let operations ← args.filterMapM fun y => do
        let some i ← ownType? (← inferType y) | return none
        return if y != x && i.ctors.length ≥ 2 && !(← isDefEq (← inferType y) t) then some i.name else none
      let plain := (results.head!.isAppOf ``Prod || (← ownType? whole).isSome) && (← isDefEq t whole)
      if holder.isSome || (plain && !operations.isEmpty) then
        return ← k { args, state := x, holder := holder.map (·.name), result, operations }
    return none

/-- What `serve` has to know about a step function. -/
structure Operations {σ ε α : Type} (step : σ → ε → σ × α) where
  /-- The functions of the spec that it runs. -/
  functions : List String
  /-- The operations that an event can hold. -/
  names : List String
  of : ε → List String

/-- The operations that a value of type `t` can hold, and the function that
finds those it holds. `ops` are the types that list operations. An event can
wrap them, for example together with a configuration. -/
partial def held (ops : NameSet) (t : Expr) : MetaM (Option (List String × Expr)) := do
  let t ← whnf t
  let .const n us := t.getAppFn | return none
  let some (.inductInfo i) := (← getEnv).find? n | return none
  if i.numIndices > 0 || (← isProp t) then return none
  if n == ``List then
    let some (names, f) ← held ops t.appArg! | return none
    return some (names, ← mkAppM ``List.flatMap #[f])
  let params := t.getAppArgs
  let mut names := []
  let mut arms := #[]
  for c in i.ctors do
    let own := if ops.contains n then [toString (privateToUserName c)] else []
    let (inner, arm) ← forallTelescope (← instantiateForall (← inferType (.const c us)) params) fun xs _ => do
      let mut inner := own
      let mut arm := toExpr own
      unless i.isRec || i.isNested do
        for x in xs do
          if let some (ns, f) ← held ops (← inferType x) then
            inner := inner ++ ns
            arm ← mkAppM ``List.append #[arm, f.beta #[x]]
      return (inner, ← mkLambdaFVars xs arm)
    names := names ++ inner
    arms := arms.push arm
  if names.isEmpty then return none
  withLocalDeclD `e t fun e => do
    let motive ← mkLambdaFVars #[e] (mkApp (.const ``List [0]) (.const ``String []))
    let cases := mkAppN (.const (mkCasesOnName n) (1 :: us)) (params ++ #[motive, e] ++ arms)
    return some (names.eraseDups, ← mkLambdaFVars #[e] cases)

open Elab Tactic in
/-- Finds the `Operations` of a step function. -/
elab "leanstep_operations" : tactic => withMainContext do
  let goal ← getMainGoal
  let #[σ, ε, α, step] := (← instantiateMVars (← goal.getType)).getAppArgs | throwError "no step function"
  if step.eta.getAppFn.isFVar then throwError "give LeanStep.serve the step function itself, not a variable"
  let env ← getEnv
  let mut functions := []
  let mut ops : NameSet := {}
  if let some i ← ownType? ε then
    if i.ctors.length ≥ 2 then ops := ops.insert i.name
  for n in uses env step.getUsedConstants.toList do
    let some c := env.find? n | continue
    if let some found ← withChange c (pure ·.operations) then
      functions := toString n :: functions
      ops := found.foldl (·.insert ·) ops
  let (names, of) := (← held ops ε).getD ([], ← withLocalDeclD `e ε fun e => mkLambdaFVars #[e] (toExpr ([] : List String)))
  goal.assign (← mkAppOptM ``Operations.mk #[σ, ε, α, step, toExpr functions, toExpr names, of])

/-- Says in `Main.lean` why a function of the spec is not compared. -/
def notCompared {α : Sort u} (_reason : String) (_function : α) : Unit := ()

variable {σ ε α : Type}

/-- The answer to each event, starting from `s`. -/
def answers (step : σ → ε → σ × α) (s : σ) : List ε → List α
  | [] => []
  | e :: es => (step s e).2 :: answers step (step s e).1 es

/-- Reads one JSON list of events per line and prints the JSON list of their
answers. Every line starts again from `init`. In the end it prints which
functions of the spec it ran, which operations no event had, and whether an
answer ever depended on the events before it. -/
partial def serve [FromJson ε] [ToJson α] (init : σ) (step : σ → ε → σ × α)
    (operations : Operations step := by leanstep_operations) : IO UInt32 :=
  loop operations.names false
where
  loop (untried : List String) (order : Bool) : IO UInt32 := do
    let out ← IO.getStdout
    let line ← (← IO.getStdin).getLine
    if line.isEmpty then
      out.putStrLn (Json.mkObj [("functions", toJson operations.functions), ("untried", toJson untried),
        ("order", toJson order)]).compress
      return 0
    match Json.parse line >>= fromJson? with
    | .error e => IO.eprintln e; return 1
    | .ok (es : List ε) =>
      let as := (answers step init es).map toJson
      out.putStrLn (toJson as).compress
      out.flush
      let order := order || (es.zip as).any fun (e, a) => (toJson (step init e).2).compress != a.compress
      loop (es.foldl (fun left e => if left.isEmpty then left else left.removeAll (operations.of e)) untried) order

end LeanStep
