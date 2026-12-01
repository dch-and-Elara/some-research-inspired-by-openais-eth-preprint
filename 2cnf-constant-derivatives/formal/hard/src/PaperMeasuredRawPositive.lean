import CanonicalRawHard
import SignedSourceWidth

set_option autoImplicit false
namespace WidthPaper.ReductionComplete.Normalize

open Emitter SignedLift

/-- The uniform fixed program constructs the actual encoded SAT3 inputs from
arbitrary words of the frozen NP language model, in its own physical clock. -/
theorem paper_rawNP_words : MeasuredSATWordGenerators :=
  generators_of_fieldHard FinalHard.RawTableau.rawNP_canonicalSATFieldHard

/-- The ordinary-machine elimination of both generator premises for the
positive unit-free family. This is conditional only on the manuscript's
complexity hypothesis, for either target residue. -/
theorem paper_positive_lower_bound (hnp : NPNotSubsetSUBEXP) (z : Bool)
    (p : Program) (a : Nat → Nat) (C d : Nat) (ha : Sublinear a) :
    ¬ SolvesTarget p (if z then 0 else 1) (fun x => x.Positive ∧ x.UnitFree) a C d :=
  positiveNoFast_of_generated_fields FinalHard.RawTableau.rawNP_canonicalSATFieldHard hnp z p a C d ha

/-- The same physical execution starts on an arbitrary raw word, emits the
entire constructed positive instance including its supplied decomposition,
and uses width logarithmic in the length of that *original* word. -/
theorem paper_positive_sourceWidth (z : Bool) (L : Word → Prop) (np : NP L) :
    ∃ (sat : Word → SAT3) (q : Program) (D W : Nat), 0<W ∧
      q.Computes (fun w => (totalInstance (sat w).word z false 0).word) (fun w => (w.length+2)^D) ∧
      ∀ w, let x:=totalInstance (sat w).word z false 0
        x.ValidPath ∧ x.Positive ∧ x.UnitFree ∧ x.width≤W*Nat.log 2 (w.length+2) ∧
        (x.yes (if z then 0 else 1) ↔ L w) := by
  obtain ⟨sat,p,d,P,Y⟩ := paper_rawNP_words L np
  obtain ⟨E,B⟩ := scopedPositiveReduction z
  let out := fun s : SAT3 => totalInstance s.word z false 0
  have route (s : SAT3) := B s.word (Or.inl ⟨s,rfl⟩)
  let q := Program.primitive (positiveHeaderGuardMachine z)
  refine ⟨sat,p.then q,_,251*(2*(d+2)),by omega,
    composeCanonicalEmitters (out:=out) P (fun s => (route s).1),fun w => ?_⟩
  obtain ⟨t,ht,actual⟩ := P w
  have lg := machineLogLengthTransfer actual ht
  have wd := (route (sat w)).2.2.2.2.1.trans (Nat.mul_le_mul_left 251 lg)
  rw [← Nat.mul_assoc] at wd
  exact ⟨(route (sat w)).2.1,(route (sat w)).2.2.1,(route (sat w)).2.2.2.1,wd,
    (route (sat w)).2.2.2.2.2.trans ((sat3_language_encoded _).trans (Y w).symm)⟩

#print axioms paper_rawNP_words
#print axioms paper_positive_lower_bound
#print axioms paper_positive_sourceWidth
end WidthPaper.ReductionComplete.Normalize