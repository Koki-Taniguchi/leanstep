import LeanStep
import Stock

deriving instance Lean.FromJson for Event
deriving instance Lean.ToJson for Answer

def main : List String → IO UInt32
  | ["stock"] => LeanStep.serve 0 step
  | args => do IO.eprintln s!"unknown model {args}"; return 1
