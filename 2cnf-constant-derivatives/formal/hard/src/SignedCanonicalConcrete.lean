import SignedFiveBankJoin
import SignedActualTapeJoin
set_option autoImplicit false
namespace WidthPaper.ReductionComplete.Normalize
open Emitter SignedLift

/-- A genuine fixed, polynomially clocked physical machine for this sign
target and girth; none of the clause rows or decomposition bags is preloaded.
It produces the canonical frozen numbered instance, with all signs and bags. -/
theorem canonicalSigned_concrete (z : Bool) (g : Nat) : CanonicalSignedRuns z g :=
  canonicalSigned_from_framePreservingCompact z g 156 (ActualTape.compactBlock z)
    (SignedClockJoin.number (rawClauseWork z)) (SignedClockJoin.table (rawClauseWork z))
    (ActualTape.compactClockBound z g) (ActualTape.compactClockBound_poly z g)
    (ActualTape.concreteSignedCompact z g)

/-- In particular both target bits are handled (no selector axiom). -/
theorem bothSigned_concrete (g : Nat) : CanonicalSignedRuns false g ∧ CanonicalSignedRuns true g :=
  ⟨canonicalSigned_concrete false g,canonicalSigned_concrete true g⟩

/-- Canonical SAT3 -> signed instance is unconditional here; this theorem
isolates the independent arbitrary-word NP source-generation obligation. -/
theorem bothSigned_sourceWidth (raw : CanonicalSATFieldHard) (g : Nat) (z : Bool)
    (L : Word → Prop) (np : NP L) :
    ∃ (sat : Word → SAT3) (q : Program) (D W : Nat), 0<W ∧
      q.Computes (fun w => (totalInstance (sat w).word z true g).word) (fun w => (w.length+2)^D) ∧
      ∀ w, let x:=totalInstance (sat w).word z true g
        x.ValidPath ∧ SignedTargetPromise g x ∧ x.width≤W*Nat.log 2 (w.length+2) ∧
        (x.yes (if z then 0 else 1) ↔ L w) :=
  rawSignedJointEmitterSourceWidth (generators_of_fieldHard raw) z g (canonicalSigned_concrete z g) L np

theorem bothSigned_lowerBounds (raw : CanonicalSATFieldHard) (np : NPNotSubsetSUBEXP) (g : Nat) :
    ∀ (z : Bool) (solver : Program) (a : Nat → Nat) (C d : Nat), Sublinear a →
      ¬ SolvesTarget solver (if z then 0 else 1) (SignedTargetPromise g) a C d := by
  intro z solver a C d ha
  exact signedNoFast_of_wordGenerators (generators_of_fieldHard raw) np z g
    (canonicalSigned_concrete z g) solver a C d ha

#print axioms canonicalSigned_concrete
#print axioms bothSigned_sourceWidth
#print axioms bothSigned_lowerBounds
end WidthPaper.ReductionComplete.Normalize
