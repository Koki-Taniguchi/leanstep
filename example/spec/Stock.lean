inductive Event where
  | add (n : Nat)
  | take (n : Nat)
  | clear

structure Answer where
  ok : Bool
  left : Nat

/-- What is left after an event, and the answer to it. -/
def step (left : Nat) : Event → Nat × Answer
  | .add n => (left + n, ⟨true, left + n⟩)
  | .take n => if n ≤ left then (left - n, ⟨true, left - n⟩) else (left, ⟨false, left⟩)
  | .clear => (0, ⟨true, 0⟩)

/-- What was taken and what is left add up to what there was. -/
theorem take_adds_up (left n : Nat) (h : (step left (.take n)).2.ok = true) :
    n + (step left (.take n)).1 = left := by
  by_cases hn : n ≤ left <;> simp_all [step]
