import SignedCanonicalConcrete
import PaperMeasuredRawPositive

set_option autoImplicit false
namespace WidthPaper.ReductionComplete.Normalize

open Emitter SignedLift

/-- Actual raw-input polynomial-time generator and exact sign, girth and
source-width certificate, all for the same canonical serialized output. -/
theorem paper_signed_sourceWidth (g : Nat) (z : Bool) (L : Word → Prop) (np : NP L) :
    ∃ (sat : Word → SAT3) (q : Program) (D W : Nat), 0<W ∧
      q.Computes (fun w => (totalInstance (sat w).word z true g).word) (fun w => (w.length+2)^D) ∧
      ∀ w, let x:=totalInstance (sat w).word z true g
        x.ValidPath ∧ SignedTargetPromise g x ∧ x.width≤W*Nat.log 2 (w.length+2) ∧
        (x.yes (if z then 0 else 1) ↔ L w) :=
  bothSigned_sourceWidth FinalHard.RawTableau.rawNP_canonicalSATFieldHard g z L np

/-- For every fixed girth and each of the two residue targets the signed
read-three lower bound has no additional reduction, source, serialization
or cost-interface hypotheses. The complexity assumption is explicit. -/
theorem paper_signed_lower_bound (hnp : NPNotSubsetSUBEXP) (g : Nat) (z : Bool)
    (p : Program) (a : Nat → Nat) (C d : Nat) (ha : Sublinear a) :
    ¬ SolvesTarget p (if z then 0 else 1) (SignedTargetPromise g) a C d :=
  bothSigned_lowerBounds FinalHard.RawTableau.rawNP_canonicalSATFieldHard hnp g z p a C d ha

theorem paper_signed_target_zero (hnp : NPNotSubsetSUBEXP) (g : Nat)
    (p : Program) (a : Nat → Nat) (C d : Nat) (ha : Sublinear a) :
    ¬ SolvesTarget p 0 (SignedTargetPromise g) a C d :=
  paper_signed_lower_bound hnp g true p a C d ha

theorem paper_signed_target_one (hnp : NPNotSubsetSUBEXP) (g : Nat)
    (p : Program) (a : Nat → Nat) (C d : Nat) (ha : Sublinear a) :
    ¬ SolvesTarget p 1 (SignedTargetPromise g) a C d :=
  paper_signed_lower_bound hnp g false p a C d ha

#print axioms paper_signed_sourceWidth
#print axioms paper_signed_lower_bound
#print axioms paper_signed_target_zero
#print axioms paper_signed_target_one
end WidthPaper.ReductionComplete.Normalize