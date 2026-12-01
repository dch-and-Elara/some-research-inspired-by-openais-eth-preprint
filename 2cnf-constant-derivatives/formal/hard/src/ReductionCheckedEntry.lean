import ReductionFamilies
import ReductionSerializer
import ReductionBudget

set_option autoImplicit false

namespace WidthPaper.ReductionComplete

open Emitter SignedLift

/-- Output the same checked instance on both canonical and permissively
parsed inputs when their literal encodings agree. -/
theorem canonical_positive_checked (s : SAT3) (z : Bool) (g : Nat) :
    ∃ x : PathInstance, canonicalInstance s.word z false g = some x ∧
      x.ValidPath ∧ x.Positive ∧ x.UnitFree ∧ x.width ≤ 251*Nat.log 2 (s.word.length+2) := by
  obtain ⟨x,hx,_,_,hv,hp,hu,hw⟩ := positive_checked_all s z
  refine ⟨x,?_,hv,hp,hu,hw.trans (widthBound_mul _)⟩
  simp [canonicalInstance,readCanonical_encoded,SignedWord.compile,hx]

theorem actual_rejects_noncanonical (z signed : Bool) (g : Nat) :
    canonicalWord [false,false] z signed g = none := by
  obtain ⟨s,hs,hy,hnot⟩ := parsed_noncanonical
  have hne : s.word ≠ [false,false] := fun h => hnot ⟨s,h,hy⟩
  simp [canonicalWord,canonicalInstance,readCanonical,hs,hne]

#print axioms canonical_positive_checked
#print axioms actual_rejects_noncanonical

end WidthPaper.ReductionComplete

