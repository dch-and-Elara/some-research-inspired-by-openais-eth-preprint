import DenseRowsFromSource
import DenseRetainInput

set_option autoImplicit false

namespace WidthPaper.ReductionComplete.Normalize

open ReadTwo FinalHard.Blocks

/-- A physical entry point for rescanning source occurrences. Run the
whole dictionary and rank-table producer once and retain the source
word for a subsequent scan. -/
def retainedRows : Block (rowsMachine.work+2) := StackWire.retainInput rowsMachine

theorem retainedRows_runs (s : SAT3) :
    let L := s.word.length
    ∃ t ≤ 4039*L+54+(sortStepCost L L+1)*L+18*(L*(2*L+1))+(27*L+7)*(3*L),
      ∃ z, retainedRows.Run (retainedRows.machine.initial s.word).stack t z ∧
        z 1 = DenseTable.rowWire (DenseRank.sparseKeys s) 0 ∧
        z (StackWire.savedBank rowsMachine) = s.word := by
  dsimp only
  obtain ⟨t,ht,run⟩ := rowsMachine_runs s
  obtain ⟨z,r,h,kept⟩ := StackWire.retainInput_runs run
  exact ⟨6*s.word.length+2+t,by omega,z,r,h,kept⟩

#print axioms retainedRows_runs

end WidthPaper.ReductionComplete.Normalize

