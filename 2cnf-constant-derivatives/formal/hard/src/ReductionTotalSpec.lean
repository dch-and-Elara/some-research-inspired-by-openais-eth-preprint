import ReductionSemantics
import SmallSignedWord
import ReductionCheckedEntry

set_option autoImplicit false

namespace WidthPaper.ReductionComplete

open Emitter SignedLift

/-- A malformed word also has a valid promised output if a consumer needs
a total map. This is an explicit, already verified no instance. -/
def fallbackInstance (zero signed : Bool) (g : Nat) : PathInstance :=
  if signed then SignedWord.fixedSigned g zero false else fixedInstance zero false

def totalInstance (w : Word) (zero signed : Bool) (g : Nat) : PathInstance :=
  (canonicalInstance w zero signed g).getD (fallbackInstance zero signed g)

private theorem fixed_clause_exists (z a : Bool) : (fixedInstance z a).clauses ≠ [] := by
  cases z <;> cases a <;> decide

theorem fallback_no (z signed : Bool) (g : Nat) :
    ¬ (fallbackInstance z signed g).yes (if z then 0 else 1) := by
  cases signed
  · simpa [fallbackInstance] using (fixed_decision z false).not.mpr (by decide : ¬ false = true)
  · let old := fixedInstance z false
    have base := liftNumbered_exact old (fixed_path z false) (fixed_structure z false).2.1
      (fixed_clause_exists z false) (fixed_structure z false).1 g z
    obtain ⟨_,_,_,_,_,_,_,_,sem⟩ := base
    exact sem.not.mpr ((fixed_decision z false).not.mpr (by decide))

theorem totalInstance_semantics (w : Word) (z signed : Bool) (g : Nat) :
    (totalInstance w z signed g).yes (if z then 0 else 1) ↔ SAT3Language w := by
  unfold totalInstance
  rw [← canonical_semantics_all_words w z signed g]
  cases h : canonicalInstance w z signed g with
  | none => simp [acceptedWord,h,fallback_no]
  | some x => simp [acceptedWord,h]

#print axioms fallback_no
#print axioms totalInstance_semantics

end WidthPaper.ReductionComplete


