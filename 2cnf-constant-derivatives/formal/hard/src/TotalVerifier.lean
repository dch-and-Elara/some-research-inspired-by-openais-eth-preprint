import PrepareClock
import PreparedVerifier
import PaddedVerifierLanguage

namespace WidthPaper.FinalHard

open WidthPaper.VII
open Paper7.ReductionLanguages (Accepts Input Verifier PolyBound)
set_option autoImplicit false

def verifyPayload (p : Program) (C d : Nat) (x payload : Word) : Bool :=
  match unpadWitness payload with
  | none => false
  | some w => if w.length ≤ witnessCapacity C d x then verifyAt p C d x w else false

def finishVerifier (p : Program) (C d : Nat) : Program :=
  .then (.primitive (prepareClock p C d).machine) (.primitive (clocked p.flatten))

/-- The actual three physical stages share only their adjoining output
and input banks. The stack backend flattens them into one machine. -/
def completeStack (p : Program) (C d : Nat) : Program :=
  .then (.primitive unpackPair) (finishVerifier p C d)

private theorem finish_reject (p : Program) (C d : Nat) :
    ∃ t ≤ 10, (finishVerifier p C d).Runs [false] t [false] := by
  obtain ⟨u,hu,hr⟩ := clocked_run p.flatten [] 0
  change u ≤ 6 at hu
  change (Program.primitive (clocked p.flatten)).Runs [false] u [false] at hr
  exact ⟨3+1+u,by omega,.then (prepareClock_reject p C d) hr⟩

def fullEnvelope (p : Program) (C d l : Nat) : Nat :=
  clockEnvelope p C d l+6*l+2*(C*(l+2)^d)+30

theorem fullEnvelope_poly (p : Program) (C d : Nat) :
    PolyBound (fun l => fullEnvelope p C d l) := by
  have n : PolyBound (fun l : Nat => l) := PolyBound.identity
  have q := (PolyBound.constant C).mul ((n.add (PolyBound.constant 2)).pow d)
  exact ((((clockEnvelope_poly p C d).add ((PolyBound.constant 6).mul n)).add
    ((PolyBound.constant 2).mul q)).add (PolyBound.constant 30))

private theorem pair_size (x w : Word) : (pairWord x w).length = 2*x.length+1+w.length := by
  simp [pairWord]
  omega

/-- All well-formed pair inputs, including unrestricted payload lengths,
terminate with precisely the pointwise verifier answer. -/
theorem completeStack_pair (p : Program) (C d : Nat) (x payload : Word) :
    ∃ t ≤ fullEnvelope p C d (pairWord x payload).length,
      (completeStack p C d).Runs (pairWord x payload) t [verifyPayload p C d x payload] := by
  let l := (pairWord x payload).length
  have hl : l = 2*x.length+1+payload.length := pair_size _ _
  obtain ⟨a,ha,unpack⟩ := unpackPair_run x payload
  unfold verifyPayload
  cases ht : unpadWitness payload with
  | none =>
    rw [ht] at unpack
    obtain ⟨b,hb,out⟩ := finish_reject p C d
    refine ⟨a+1+b,?_,.then unpack out⟩
    unfold fullEnvelope
    change a+1+b ≤ clockEnvelope p C d l+6*l+2*(C*(l+2)^d)+30
    omega
  | some w =>
    dsimp only
    rw [ht] at unpack
    obtain ⟨b,hb,prep⟩ := prepareClock_pair p C d x w
    have hlength := unpadWitness_length ht
    have hwlen : (pairWord x w).length ≤ l := by rw [pair_size,hl]; omega
    have hb' := hb.trans (prepareCost_le p C d x.length (pairWord x w).length l (by omega) hwlen)
    by_cases hw : w.length ≤ witnessCapacity C d x
    · rw [if_pos hw] at prep ⊢
      obtain ⟨c,hc,h⟩ := run_with_original_cutoff p C d x w
      have hf : requestedFuel p C d x w ≤ C*(l+2)^d :=
        (Nat.sub_le _ _).trans (Nat.mul_le_mul_left C (Nat.pow_le_pow_left (Nat.add_le_add_right hwlen 2) d))
      refine ⟨a+1+(b+1+c),?_,.then unpack (.then prep h)⟩
      unfold fullEnvelope
      change a+1+(b+1+c) ≤ clockEnvelope p C d l+6*l+2*(C*(l+2)^d)+30
      omega
    · rw [if_neg hw] at prep ⊢
      obtain ⟨c,hc,h⟩ := clocked_run p.flatten [] 0
      change c ≤ 6 at hc
      change (Program.primitive (clocked p.flatten)).Runs [false] c [false] at h
      refine ⟨a+1+(b+1+c),?_,.then unpack (.then prep h)⟩
      unfold fullEnvelope
      change a+1+(b+1+c) ≤ clockEnvelope p C d l+6*l+2*(C*(l+2)^d)+30
      omega

theorem completeStack_bad_pair (p : Program) (C d : Nat) (raw : Word)
    (bad : ¬ ∃ x payload, raw = pairWord x payload) :
    ∃ t ≤ 2*raw.length+16, (completeStack p C d).Runs raw t [false] := by
  obtain ⟨a,ha,unpack⟩ := unpackPair_reject raw bad
  obtain ⟨b,hb,out⟩ := finish_reject p C d
  exact ⟨a+1+b,by omega,.then unpack out⟩

theorem completeStack_total (p : Program) (C d : Nat) :
    ∃ K e, ∀ raw, ∃ t ≤ K*(raw.length+1)^e, ∃ b : Bool,
      (completeStack p C d).flatten.Runs ((completeStack p C d).flatten.initial raw) t [b] := by
  classical
  obtain ⟨K,e,clock⟩ := fullEnvelope_poly p C d
  refine ⟨K,e,fun raw => ?_⟩
  have hr : ∃ t ≤ fullEnvelope p C d raw.length, ∃ b : Bool,
      (completeStack p C d).Runs raw t [b] := by
    by_cases h : ∃ x payload, raw = pairWord x payload
    · obtain ⟨x,payload,rfl⟩ := h
      obtain ⟨t,ht,run⟩ := completeStack_pair p C d x payload
      exact ⟨t,ht,_,run⟩
    · obtain ⟨t,ht,run⟩ := completeStack_bad_pair p C d raw h
      exact ⟨t,ht.trans (by unfold fullEnvelope; omega),false,run⟩
  obtain ⟨t,ht,b,run⟩ := hr
  obtain ⟨u,hu,hflat⟩ := run.flatten_execution
  exact ⟨u,(show u ≤ t by omega).trans (ht.trans (clock _)),b,hflat⟩

noncomputable def completeVerifier (p : Program) (C d : Nat) : Verifier :=
  let h := completeStack_total p C d
  ordinaryVerifier (completeStack p C d).flatten (Classical.choose h) (Classical.choose (Classical.choose_spec h))
    (Classical.choose_spec (Classical.choose_spec h))

theorem completeVerifier_bad_pair (p : Program) (C d : Nat) (input : Input)
    (bad : ¬ ∃ x payload, inputWord input = pairWord x payload) :
    ¬ Accepts (completeVerifier p C d).decider input := by
  obtain ⟨t,_,run⟩ := completeStack_bad_pair p C d (inputWord input) bad
  obtain ⟨u,_,h⟩ := run.flatten_execution
  obtain ⟨v,_,halt,ans⟩ := decider_run input h
  change ¬ Accepts (decider (completeStack p C d).flatten) input
  rintro ⟨w,hw,ok⟩
  rw [Paper7.ReductionLanguages.terminal_equal _ _ w v hw halt,ans] at ok
  contradiction

theorem completeVerifier_pair (p : Program) (C d : Nat) (x : Input) {n : Nat} (bits : Fin n → Bool) :
    Accepts (completeVerifier p C d).decider (Paper7.ReductionLanguages.pair x bits) ↔
      verifyPayload p C d (inputWord x) (List.ofFn bits) = true := by
  let input := Paper7.ReductionLanguages.pair x bits
  let M := (completeStack p C d).flatten
  have hi : inputWord input = pairWord (inputWord x) (List.ofFn bits) := inputWord_pair _ _
  obtain ⟨t,_,run⟩ := completeStack_pair p C d (inputWord x) (List.ofFn bits)
  obtain ⟨u,_,h⟩ := run.flatten_execution
  rw [← hi] at h
  obtain ⟨v,_,halt,ans⟩ := decider_run input h
  change Accepts (decider M) input ↔ _
  constructor
  · rintro ⟨w,hw,ok⟩
    rw [Paper7.ReductionLanguages.terminal_equal _ _ w v hw halt,ans] at ok
    exact ok
  · intro yes
    exact ⟨v,halt,ans.trans yes⟩

/-- From the original variable-witness NP language to a fixed-width
verifier on one ordinary machine, in the exact Paper VII input format. -/
theorem original_np_to_paper7 {L : Word → Prop} (h : NP L) :
    Paper7.ReductionLanguages.NP (fun x => L (inputWord x)) := by
  obtain ⟨p,C,d,sem⟩ := h
  apply padded_verifier_np p C d sem (completeVerifier p C d)
  intro x bits
  have hlen : (inputWord x).length = x.1 := List.length_ofFn
  have beq :
      List.ofFn (fun i => bits (Fin.cast (congrArg (importedWitnessWidth C d) hlen) i)) =
        List.ofFn bits := by
    apply List.ext_get
    · simp [hlen]
    · intro i h₁ h₂
      simp [List.get_eq_getElem]
  rw [completeVerifier_pair]
  constructor
  · intro yes
    refine ⟨hlen,?_⟩
    change verifyPayload p C d (inputWord x) _ = true
    rwa [beq]
  · rintro ⟨_,yes⟩
    change verifyPayload p C d (inputWord x) _ = true at yes
    rwa [beq] at yes

end WidthPaper.FinalHard

#print axioms WidthPaper.FinalHard.completeStack_pair
#print axioms WidthPaper.FinalHard.completeStack_bad_pair
#print axioms WidthPaper.FinalHard.completeStack_total
#print axioms WidthPaper.FinalHard.completeVerifier_bad_pair
#print axioms WidthPaper.FinalHard.completeVerifier_pair
#print axioms WidthPaper.FinalHard.original_np_to_paper7
