import SignedDeadlineAfter

set_option autoImplicit false

namespace WidthPaper.ReductionComplete.Normalize

open FinalHard.Blocks StackWire ReadTwo

theorem firstRoute_emptyWindow (x : Nat) (E : List EdgeIds) :
    firstRoute x x E = E.length := by
  have absent (u : Nat) : withinSlots x x u = false := by
    unfold withinSlots
    cases decide (u < x) <;> rfl
  induction E with
  | nil => exact rfl
  | cons e es ih =>
    simp [firstRoute,routeHit,absent,ih]

/-- Count actual matching rows with an empty query window; the exact sentinel
is the input's real record count, not a proof-supplied bound. -/
theorem physicalEdgeCount_runs {d : Nat} (s : Store d) (table same out : Bank d)
    (E : List EdgeIds) (v U : Nat)
    (read : s table = (positiveRowsWire E).reverse) (x : s same = marks v)
    (fit : ∀ e ∈ E, e.1 ≤ U ∧ e.2 ≤ U) (bound : v ≤ U) :
    ∃ t ≤ deadlineAfterBudget (positiveRowsWire E).length E.length v v U,
      (deadlineAfter table same same out).Run (twoStores s (emptyStore 26)) t
        (twoStores (put s out (marks E.length++s out)) (emptyStore 26)) := by
  obtain ⟨t,ht,A⟩ := deadlineAfter_runs s table same same out E v v U read x x fit bound bound
  rw [firstRoute_emptyWindow v E] at A
  exact ⟨t,ht,A⟩

#print axioms physicalEdgeCount_runs

end WidthPaper.ReductionComplete.Normalize

