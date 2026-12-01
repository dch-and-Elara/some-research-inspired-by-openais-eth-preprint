import ScheduleOuterCrown

set_option autoImplicit false

namespace WidthPaper.ReductionComplete.Normalize

open ReadTwo FinalHard.Blocks StackWire

/-- Outer edges in the same order as the final crown's unsorted edge
suffix. The count and both offsets remain in physical registers. -/
theorem outerCrownExact_runs (start top count M : Nat) (out : Word)
    (fits : max (top+count) (start+count) ≤ M) :
    ∃ t ≤ ((28*M+75)*M+12)*M+1,
      outerCrownBlock.Run (outerCrownStore start top count 0 out) t
        (outerCrownStore start top 0 count
          ((numericCNFWire ((FinalTail.outerEdges start top count).map fun e => [e.1,e.2])).reverse++out)) := by
  have a := (max_le_iff.mp fits).1
  have b := (max_le_iff.mp fits).2
  obtain ⟨t,ht,run⟩ := outerCrownBlock_runs start top count 0 M out
    (by simpa only [Nat.add_zero] using And.intro a b)
  have here : top ≤ M := by omega
  have all : count ≤ M := by omega
  have wider : (28*M+75)*top+12 ≤ (28*M+75)*M+12 :=
    Nat.add_le_add_right (Nat.mul_le_mul_left _ here) 12
  refine ⟨t,ht.trans (Nat.add_le_add_right (Nat.mul_le_mul wider all) 1),?_⟩
  simpa only [Nat.zero_add,outerNumeric_exact] using run

#print axioms outerCrownExact_runs
end WidthPaper.ReductionComplete.Normalize
