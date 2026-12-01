import VerifierConnection
import UnpackPair

namespace WidthPaper.FinalHard

open WidthPaper.VII
open Paper7.ReductionLanguages (Accepts Input)

set_option autoImplicit false

/-- Specification of the intermediate word. The empty clock rejects
even when the original verifier would have accepted the empty word. -/
def preparedVerifierWord (p : Program) (C d : Nat) (x : Word)
    (payload : Fin (importedWitnessWidth C d x.length) → Bool) : Word :=
  match unpadWitness (List.ofFn payload) with
  | none => fuelWord 0 []
  | some w =>
    if w.length ≤ witnessCapacity C d x then
      fuelWord (requestedFuel p C d x w) (pairWord x w)
    else fuelWord 0 []

private theorem rejects_empty_clock (p : Program) :
    ¬ Accepts (clockedVerifier p).decider (toSizedBits (fuelWord 0 [])) := by
  intro ha
  unfold clockedVerifier at ha
  rw [ordinaryVerifier_accepts] at ha
  obtain ⟨t,hr⟩ := ha
  change (clocked p.flatten).Runs ((clocked p.flatten).initial (fuelWord 0 [])) t [true] at hr
  obtain ⟨k,_,h⟩ := clocked_run p.flatten [] 0
  cases h with
  | primitive h =>
    exact Bool.false_ne_true (List.cons.inj (h.unique hr).2).1

theorem preparedVerifier_accepts (p : Program) (C d : Nat) (x : Word)
    (payload : Fin (importedWitnessWidth C d x.length) → Bool) :
    Accepts (clockedVerifier p).decider (toSizedBits (preparedVerifierWord p C d x payload)) ↔
      verifyFixed p C d x payload = true := by
  unfold preparedVerifierWord verifyFixed
  cases unpadWitness (List.ofFn payload) with
  | none => simp [rejects_empty_clock]
  | some w =>
    dsimp only
    by_cases hw : w.length ≤ witnessCapacity C d x
    · rw [if_pos hw,if_pos hw,clockedVerifier_accepts_cutoff,verifyAt_iff]
    · simp [hw,rejects_empty_clock]

theorem preparedVerifier_stack_runtime (p : Program) (C d : Nat) :
    ∃ K e, ∀ x payload, ∃ t ≤ K*(x.length+1)^e,
      (Program.primitive (clocked p.flatten)).Runs (preparedVerifierWord p C d x payload) t
        [verifyFixed p C d x payload] := by
  obtain ⟨K,e,hpoly⟩ := requestedFuel_poly p C d
  refine ⟨K+6,e,fun x payload => ?_⟩
  have hpow : 1 ≤ (x.length+1)^e := Nat.pow_pos (by omega)
  obtain ⟨t₀,ht₀,hr₀⟩ := clocked_run p.flatten [] 0
  change t₀ ≤ 6 at ht₀
  change (Program.primitive (clocked p.flatten)).Runs (fuelWord 0 []) t₀ [false] at hr₀
  have h6 : t₀ ≤ (K+6)*(x.length+1)^e := by
    rw [Nat.add_mul]
    omega
  unfold preparedVerifierWord verifyFixed
  cases unpadWitness (List.ofFn payload) with
  | none => exact ⟨t₀,h6,hr₀⟩
  | some w =>
    dsimp only
    by_cases hw : w.length ≤ witnessCapacity C d x
    · rw [if_pos hw,if_pos hw]
      obtain ⟨t,ht,hr⟩ := run_with_original_cutoff p C d x w
      exact ⟨t,(ht.trans (hpoly x w hw)).trans (Nat.mul_le_mul_right _ (by omega)),hr⟩
    · rw [if_neg hw,if_neg hw]
      exact ⟨t₀,h6,hr₀⟩

theorem typed_pair_unpack (x : Input) {n : Nat} (payload : Fin n → Bool) :
    ∃ t ≤ 4*x.1+2*n+7,
      (Program.primitive unpackPair).Runs (inputWord (Paper7.ReductionLanguages.pair x payload)) t
        (match unpadWitness (List.ofFn payload) with
        | none => [false]
        | some w => true :: pairWord (inputWord x) w) := by
  rw [inputWord_pair]
  obtain ⟨t,ht,hr⟩ := unpackPair_run (inputWord x) (List.ofFn payload)
  exact ⟨t,by simpa [inputWord] using ht,hr⟩

/-- This is the exact existential semantics after producing the intermediate
word, including for padded payloads whose last marker is absent or too late. -/
theorem preparedVerifier_language {L : Word → Prop} (p : Program) (C d : Nat)
    (h : ∀ x, L x ↔
      ∃ w, w.length ≤ witnessCapacity C d x ∧
        ∃ t ≤ C*((pairWord x w).length+2)^d,p.Runs (pairWord x w) t [true]) :
    ∀ x, L x ↔ ∃ payload,
      Accepts (clockedVerifier p).decider (toSizedBits (preparedVerifierWord p C d x payload)) := by
  intro x
  rw [h,← verifyFixed_iff]
  exact exists_congr (fun payload => (preparedVerifier_accepts p C d x payload).symm)

end WidthPaper.FinalHard

#print axioms WidthPaper.FinalHard.preparedVerifier_accepts
#print axioms WidthPaper.FinalHard.preparedVerifier_stack_runtime
#print axioms WidthPaper.FinalHard.typed_pair_unpack
#print axioms WidthPaper.FinalHard.preparedVerifier_language
