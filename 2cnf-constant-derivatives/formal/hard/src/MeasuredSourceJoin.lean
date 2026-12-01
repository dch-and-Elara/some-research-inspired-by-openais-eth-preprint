import SignedMeasuredDispatch

set_option autoImplicit false

namespace WidthPaper.ReductionComplete.Normalize

open Emitter SignedLift

/-- An actual raw binary generator, not merely a polynomial-size formula assignment. -/
def MeasuredSATWordGenerators : Prop :=
  ∀ L : Word → Prop, NP L → ∃ (sat : Word → SAT3) (q : Program) (D : Nat),
    q.Computes (fun x => (sat x).word) (fun x => (x.length+2)^D) ∧
    ∀ x, L x ↔ (sat x).yes

theorem generators_of_fieldHard (raw : CanonicalSATFieldHard) : MeasuredSATWordGenerators := by
  intro L np
  obtain ⟨sat,p,D,h,correct⟩ := raw L np
  exact ⟨sat,.then p (.primitive serializer),D+5,measuredCanonicalInputs sat p D h,correct⟩

/-- Exact reduction on the original raw word: both steps and their switch cost
are measured in one run. The second program needs to accept only SAT generator
images. Its bound in the intermediate length is transferred by the first
physical run, never by an assumed length estimate on an abstract map. -/
theorem composeCanonicalEmitters {sat : Word → SAT3} {first second : Program}
    {D E : Nat} {out : SAT3 → PathInstance}
    (raw : first.Computes (fun w => (sat w).word) (fun w => (w.length+2)^D))
    (image : ∀ s : SAT3, ∃ u ≤ (s.word.length+2)^E, second.Runs s.word u (out s).word) :
    (first.then second).Computes (fun w => (out (sat w)).word)
      (fun w => (w.length+2)^(max D ((D+2)*E)+2)) := by
  intro w
  obtain ⟨a,ha,A⟩ := raw w
  obtain ⟨b,hb,B⟩ := image (sat w)
  have ha' : a ≤ (w.length+2)^D := ha
  have length := run_word_length_bound A ha'
  have bcap : b ≤ (w.length+2)^((D+2)*E) := by
    rw [Nat.pow_mul]
    exact hb.trans (Nat.pow_le_pow_left length E)
  let K := max D ((D+2)*E)
  have bc : b ≤ (w.length+2)^K :=
    bcap.trans (Nat.pow_le_pow_right (by omega) (Nat.le_max_right ..))
  have ac : a ≤ (w.length+2)^K :=
    ha'.trans (Nat.pow_le_pow_right (by omega) (Nat.le_max_left ..))
  have pos : 1 ≤ (w.length+2)^K := Nat.pow_pos (by omega)
  have four : 4 ≤ (w.length+2)^2 := Nat.pow_le_pow_left (by omega : 2 ≤ w.length+2) 2
  have fourfold := Nat.mul_le_mul_left ((w.length+2)^K) four
  refine ⟨a+1+b,?_,.then A B⟩
  change a+1+b ≤ (w.length+2)^(K+2)
  rw [Nat.pow_add]
  omega

/-- Starting with an NP source bit string, produce the complete canonical path
instance, together with the promise and the target-bit equivalence on that very
instance. Width is the frozen output bound relative to the intermediate SAT3
input, rather than an invented stronger bound relative to an uncharged certificate. -/
theorem rawSignedJointEmitter (generators : MeasuredSATWordGenerators) (z : Bool) (g : Nat)
    (signed : CanonicalSignedRuns z g) (L : Word → Prop) (np : NP L) :
    ∃ (sat : Word → SAT3) (q : Program) (D : Nat),
      q.Computes (fun w => (totalInstance (sat w).word z true g).word) (fun w => (w.length+2)^D) ∧
      ∀ w, let x := totalInstance (sat w).word z true g
        x.ValidPath ∧ SignedTargetPromise g x ∧ x.width ≤ 504*Nat.log 2 ((sat w).word.length+2) ∧
        (x.yes (if z then 0 else 1) ↔ L w) := by
  obtain ⟨sat,p,d,P,Y⟩ := generators L np
  obtain ⟨q,e,Q⟩ := signed
  let out := fun s : SAT3 => totalInstance s.word z true g
  refine ⟨sat,p.then q,_,composeCanonicalEmitters (out := out) P Q,fun w => ?_⟩
  obtain ⟨v,u,b,r,pol,gir,wd⟩ := totalInstance_signed (sat w).word z g
  exact ⟨v,⟨u,b,r,pol,gir⟩,wd,
    (totalInstance_semantics (sat w).word z true g).trans ((sat3_language_encoded (sat w)).trans (Y w).symm)⟩

/-- Lower-bound consumer for a generator which directly emits canonical SAT3
bytes. This does not assume that such bytes were present on auxiliary tapes. -/
theorem signedNoFast_of_wordGenerators (raw : MeasuredSATWordGenerators)
    (hnp : NPNotSubsetSUBEXP) (z : Bool) (g : Nat) (emit : CanonicalSignedRuns z g)
    (solver : Program) (a : Nat → Nat) (C d : Nat) (ha : Sublinear a) :
    ¬ SolvesTarget solver (if z then 0 else 1) (SignedTargetPromise g) a C d := by
  intro solves
  apply hnp
  intro language np
  obtain ⟨sat,p,D,P,A⟩ := raw language np
  obtain ⟨q,E,Q⟩ := emit
  let out := fun s : SAT3 => totalInstance s.word z true g
  apply subexp_of_two_measured_reductions (c:=if z then 0 else 1) (promise:=SignedTargetPromise g)
    sat p D P A out q solver E 504 C d a (by decide) ha
  · exact Q
  · exact fun s => (totalInstance_signed s.word z g).2.2.2.2.2.2
  · exact fun s => (totalInstance_signed s.word z g).1
  · intro s
    obtain ⟨_,u,b,r,pol,gir,_⟩ := totalInstance_signed s.word z g
    exact ⟨u,b,r,pol,gir⟩
  · exact fun s => (totalInstance_semantics s.word z true g).trans (sat3_language_encoded s)
  · exact solves

/-- Plug-in point for the frozen paper for BOTH target residues. The premises
are exactly the two unfinished physical producers, not existence of a semantic
map or emission of clauses in the absence of path bags. -/
theorem signedNoFast_both_of_measured_producers (raw : CanonicalSATFieldHard)
    (hnp : NPNotSubsetSUBEXP) (g : Nat)
    (fields : ∀ z : Bool, ∃ q cost, StepPolynomial cost ∧ LiveSignedScalarProducer z g q cost) :
    ∀ (z : Bool) (solver : Program) (a : Nat → Nat) (C d : Nat), Sublinear a →
      ¬ SolvesTarget solver (if z then 0 else 1) (SignedTargetPromise g) a C d := by
  intro z solver a C d ha
  obtain ⟨q,c,poly,H⟩ := fields z
  exact signedNoFast_of_wordGenerators (generators_of_fieldHard raw) hnp z g
    (canonicalSigned_of_liveScalar z g q c poly H) solver a C d ha

#print axioms generators_of_fieldHard
#print axioms composeCanonicalEmitters
#print axioms rawSignedJointEmitter
#print axioms signedNoFast_of_wordGenerators
#print axioms signedNoFast_both_of_measured_producers

end WidthPaper.ReductionComplete.Normalize

