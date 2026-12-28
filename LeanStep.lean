import Lean.Data.Json
import Lean.Elab.Deriving.FromToJson

/-!
Turns a step function into a program that a Go test can ask. The step
function is the one the theorems are about, so Go is compared with what was
proved.
-/

namespace LeanStep

open Lean

variable {σ ε α : Type}

/-- The answer to each event, starting from `s`. -/
def answers (step : σ → ε → σ × α) (s : σ) : List ε → List α
  | [] => []
  | e :: es => (step s e).2 :: answers step (step s e).1 es

/-- Reads one JSON list of events per line and prints the JSON list of their
answers. Every line starts again from `init`. -/
partial def serve [FromJson ε] [ToJson α] (init : σ) (step : σ → ε → σ × α) : IO UInt32 := do
  let line ← (← IO.getStdin).getLine
  if line.isEmpty then return 0
  match Json.parse line >>= fromJson? with
  | .error e => IO.eprintln e; return 1
  | .ok (es : List ε) =>
    let out ← IO.getStdout
    out.putStrLn (toJson (answers step init es)).compress
    out.flush
    serve init step

end LeanStep
