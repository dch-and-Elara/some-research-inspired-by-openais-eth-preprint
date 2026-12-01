import MeasuredReductions
import ScheduleCanonicalPositive
import SchedulePositiveHeaderGuard

set_option autoImplicit false

namespace WidthPaper.ReductionComplete.Normalize

open WidthPaper.Emitter WidthPaper.SignedLift

/-- Same literal, list and header fields as the existing SAT3 serializer. -/
def canonicalSATFields (x : SAT3) : List Field :=
  natField x.n :: fieldList (fieldList literalFields) x.clauses

theorem canonicalSATFields_encode (x : SAT3) : fieldsEncode (canonicalSATFields x) = x.word := by
  simp [canonicalSATFields,SAT3.word]

/-- The unresolved upstream generator, stated at its exact public boundary.
It starts on the arbitrary original bit string; a SAT value is not input. -/
def CanonicalSATFieldHard : Prop :=
  ∀ L : Word → Prop, NP L →
    ∃ (sat : Word → SAT3) (p : Program) (D : Nat),
      p.Computes (fun x => fieldsWire (canonicalSATFields (sat x))) (fun x => (x.length+2)^D) ∧
      ∀ x, L x ↔ (sat x).yes

theorem measuredCanonicalInputs
    (sat : Word → SAT3) (p : Program) (D : Nat)
    (run : p.Computes (fun x => fieldsWire (canonicalSATFields (sat x))) (fun x => (x.length+2)^D)) :
    (Program.then p (.primitive serializer)).Computes
      (fun x => (sat x).word) (fun x => (x.length+2)^(D+5)) := by
  intro x
  obtain ⟨t,small,exec⟩ := run x
  obtain ⟨u,hu,R⟩ := serializer_run (canonicalSATFields (sat x))
  rw [canonicalSATFields_encode] at R
  change t ≤ (x.length+2)^D at small
  have hlen := exec.output_length_le.trans small
  change (fieldsWire (canonicalSATFields (sat x))).length ≤ (x.length+2)^D at hlen
  refine ⟨t+1+u,?_,.then exec R⟩
  change t+1+u ≤ (x.length+2)^(D+5)
  apply (show t+1+u ≤ 4*(x.length+2)^D+3 by omega).trans
  rw [pow_add]
  have hpow : 32 ≤ (x.length+2)^5 :=
    Nat.pow_le_pow_left (by omega : 2 ≤ x.length+2) 5
  have hp : 1 ≤ (x.length+2)^D := Nat.pow_pos (by omega)
  have ht := Nat.mul_le_mul_left ((x.length+2)^D) hpow
  omega

def SignedTargetPromise (g : Nat) (x : PathInstance) : Prop :=
  x.UnitFree ∧ x.Bipartite ∧ x.ReadAtMost 3 ∧
    (∀ v, (polarityIds false x.clauses).count v = 1 ∧ (polarityIds true x.clauses).count v ≤ 2) ∧ numericGirth x g

/-- The unresolved physical signed emitter, only for canonical inputs.
This uses the same complete output as the established checker. -/
def CanonicalSignedRuns (z : Bool) (g : Nat) : Prop :=
  ∃ (p : Program) (D : Nat), ∀ s : SAT3, ∃ t ≤ (s.word.length+2)^D,
    p.Runs s.word t (totalInstance s.word z true g).word

/-- For either fixed target, all costs after the one actual uniform SAT
field generator are now accounted for. No arbitrary-word positive
validator is a premise: the first stage emits encoded SAT3 values. -/
theorem positiveNoFast_of_generated_fields (hard : CanonicalSATFieldHard)
    (hnp : NPNotSubsetSUBEXP) (z : Bool)
    (solver : Program) (a : Nat → Nat) (C d : Nat) (ha : Sublinear a) :
    ¬ SolvesTarget solver (if z then 0 else 1)
      (fun x => x.Positive ∧ x.UnitFree) a C d := by
  intro solves
  apply hnp
  intro language h
  obtain ⟨sat,p,D,A,h₁⟩ := hard language h
  obtain ⟨E,B⟩ := scopedPositiveReduction z
  let out (s : SAT3) := totalInstance s.word z false 0
  have route (s : SAT3) := B s.word (Or.inl ⟨s,rfl⟩)
  apply subexp_of_two_measured_reductions (c := if z then 0 else 1) (promise := fun x => x.Positive ∧ x.UnitFree) sat (.then p (.primitive serializer)) (D+5)
    (measuredCanonicalInputs sat p D A) h₁ out (.primitive (positiveHeaderGuardMachine z))
    solver E 251 C d a (by decide) ha
  · exact fun s => (route s).1
  · exact fun s => (route s).2.2.2.2.1
  · exact fun s => (route s).2.1
  · exact fun s => ⟨(route s).2.2.1,(route s).2.2.2.1⟩
  · intro s
    exact (route s).2.2.2.2.2.trans (sat3_language_encoded s)
  · exact solves

/-- Exact same measured composition for fixed-girth signed read-three.
The two explicitly named physical producer obligations are independent. -/
theorem signedNoFast_of_generated_fields (hard : CanonicalSATFieldHard)
    (hnp : NPNotSubsetSUBEXP) (z : Bool) (g : Nat) (emit : CanonicalSignedRuns z g)
    (solver : Program) (a : Nat → Nat) (C d : Nat) (ha : Sublinear a) :
    ¬ SolvesTarget solver (if z then 0 else 1) (SignedTargetPromise g) a C d := by
  intro solves
  apply hnp
  intro language h
  obtain ⟨sat,p,D,A,h₁⟩ := hard language h
  obtain ⟨q,E,B⟩ := emit
  let out (s : SAT3) := totalInstance s.word z true g
  have shape (s : SAT3) := totalInstance_signed s.word z g
  apply subexp_of_two_measured_reductions (c := if z then 0 else 1) (promise := SignedTargetPromise g) sat (.then p (.primitive serializer)) (D+5)
    (measuredCanonicalInputs sat p D A) h₁ out q solver E 504 C d a (by decide) ha
  · exact B
  · exact fun s => (shape s).2.2.2.2.2.2
  · exact fun s => (shape s).1
  · intro s
    obtain ⟨_,u,b,r,p,hg,_⟩ := shape s
    exact ⟨u,b,r,p,hg⟩
  · intro s
    exact (totalInstance_semantics s.word z true g).trans (sat3_language_encoded s)
  · exact solves

#print axioms measuredCanonicalInputs
#print axioms positiveNoFast_of_generated_fields
#print axioms signedNoFast_of_generated_fields

end WidthPaper.ReductionComplete.Normalize
