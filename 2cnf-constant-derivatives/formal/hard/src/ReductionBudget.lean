import ReductionFamilies
import ReductionSerializer

set_option autoImplicit false

namespace WidthPaper.ReductionComplete

open Emitter SignedLift

/-- A logarithmic width bound in the precise form used by §7. -/
theorem widthBound_mul (w : Word) : widthBound w ≤ 251*Nat.log 2 (w.length+2) := by
  have h := Nat.log_pos (by decide : 1 < 2) (show 2 ≤ w.length+2 by omega)
  unfold widthBound
  omega

theorem signedWidthBound_mul (w : Word) :
    2*(widthBound w+1) ≤ 504*Nat.log 2 (w.length+2) := by
  have h := Nat.log_pos (by decide : 1 < 2) (show 2 ≤ w.length+2 by omega)
  have hw := widthBound_mul w
  omega

def signedBlock (old : PathInstance) (path : old.ValidPath) (g : Nat) : Nat :=
  fixedStride (max 3 g) *
    maxDegree (ordered (oldEdges old) (oldBagsOf old) (oldBagsOf_cover old path))

/-- Preserve the exact two budget transformations along the canonical raw entry. -/
theorem signed_budget_all (s : SAT3) (z : Bool) (g : Nat) :
    ∃ old x : PathInstance, checkedEmitter (CanonicalTrace.prune s) z false = some old ∧
      canonicalInstance s.word z true g = some x ∧
      ∃ path : old.ValidPath, let B := signedBlock old path g
        x.n = old.n*B ∧ x.budget = (if z then B*old.budget else old.n*B-old.n+old.budget) := by
  obtain ⟨old,ho,hne,_,_,_,_,_⟩ := positive_checked_all s z
  let cert := checkedEmitter_sound ho
  let x := liftNumbered old cert.1 cert.2.1 hne g z
  have parsed : readSAT3 s.word = some (s,[]) := by simpa using readSAT3_encoded s []
  have hi := SignedWord.signed_instance_exact parsed z ho hne g
  have he : canonicalInstance s.word z true g = some x := by
    rw [SignedWord.instanceOf_encoded] at hi
    simpa [canonicalInstance,readCanonical_encoded,x,liftNumbered] using hi
  obtain ⟨_,_,_,_,_,_,_,hb,_⟩ := liftNumbered_exact old cert.1 cert.2.1 hne cert.2.2 g z
  refine ⟨old,x,ho,he,cert.1,?_,hb⟩
  let es := ordered (oldEdges old) (oldBagsOf old) (oldBagsOf_cover old cert.1)
  have ne : es ≠ [] := ordered_nonempty (oldEdges old) (oldBagsOf old)
    (oldBagsOf_cover old cert.1) (oldEdges_nonempty old hne)
  change old.n*(cycleLast (max 3 g) es+1) = old.n*signedBlock old cert.1 g
  rw [fixed_block (max 3 g) ne]
  rfl

#print axioms widthBound_mul
#print axioms signed_budget_all

end WidthPaper.ReductionComplete





