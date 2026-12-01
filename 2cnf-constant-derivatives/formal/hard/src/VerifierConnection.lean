import ClockedStack
import VerifierSATWord
import AcceptRegister
import ComplexityEndpoint

namespace WidthPaper.FinalHard

open WidthPaper.VII
open WidthPaper.Emitter WidthPaper.FromCircuit
open Paper7.ReductionLanguages (PolyBound)

def requestedFuel (p : Program) (C d : Nat) (x w : Word) : Nat :=
  C*((pairWord x w).length+2)^d-p.switches

/-- The exact pointwise cutoff keeps the initial program's charged
stage switches, including a bound shorter than all switches. -/
theorem run_with_original_cutoff (p : Program) (C d : Nat) (x w : Word) :
    ∃ t ≤ 2*requestedFuel p C d x w+2*(pairWord x w).length+6,
      (Program.primitive (clocked p.flatten)).Runs
        (fuelWord (requestedFuel p C d x w) (pairWord x w)) t [verifyAt p C d x w] := by
  let T := C*((pairWord x w).length+2)^d
  obtain ⟨hr,ha⟩ := clocked_program_accepts p (pairWord x w) (requestedFuel p C d x w)
  have he : timedBit p.flatten (p.flatten.initial (pairWord x w)) (requestedFuel p C d x w) =
      verifyAt p C d x w := by
    apply Bool.eq_iff_iff.mpr
    rw [verifyAt_iff]
    by_cases hT : p.switches ≤ T
    · have h : requestedFuel p C d x w + p.switches = T := Nat.sub_add_cancel hT
      rwa [h] at ha
    · have h : requestedFuel p C d x w = 0 := Nat.sub_eq_zero_of_le (by omega : T ≤ p.switches)
      rw [h]
      change false = true ↔ _
      constructor
      · intro hf
        contradiction
      · rintro ⟨t,ht,hrun⟩
        obtain ⟨u,hu,hflat⟩ := hrun.flatten_execution
        have hu₀ : 0 < u := by
          cases hflat
          all_goals omega
        change t ≤ T at ht
        omega
  rw [he] at hr
  exact hr

theorem requestedFuel_poly (p : Program) (C d : Nat) :
    ∃ K e : Nat, ∀ x w, w.length ≤ witnessCapacity C d x →
      2*requestedFuel p C d x w+2*(pairWord x w).length+6 ≤ K*(x.length+1)^e := by
  have n : PolyBound (fun n : Nat => n) := PolyBound.identity
  have bp : PolyBound (fun n : Nat => C*(n+2)^d) :=
    (PolyBound.constant C).mul ((n.add (PolyBound.constant 2)).pow d)
  have wp : PolyBound (fun n : Nat => 2*n+1+C*(n+2)^d) :=
    (((PolyBound.constant 2).mul n).add (PolyBound.constant 1)).add bp
  have tp : PolyBound (fun n : Nat => C*(2*n+1+C*(n+2)^d+2)^d) :=
    (PolyBound.constant C).mul ((wp.add (PolyBound.constant 2)).pow d)
  obtain ⟨K,e,h⟩ := (((PolyBound.constant 2).mul tp).add
    ((PolyBound.constant 2).mul wp)).add (PolyBound.constant 6)
  refine ⟨K,e,fun x w hw => ?_⟩
  have hl : (pairWord x w).length ≤ 2*x.length+1+C*(x.length+2)^d := by
    simp only [pairWord,List.length_append,List.length_cons,List.length_nil,List.length_replicate]
    unfold witnessCapacity at hw
    omega
  have hT : requestedFuel p C d x w ≤ C*(2*x.length+1+C*(x.length+2)^d+2)^d :=
    (Nat.sub_le _ _).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
  have he := h x.length
  dsimp only at he
  omega

/-- A total ordinary machine computes exactly each successful one-bit
stack run. This lemma accounts for all inputs at the verifier boundary. -/
noncomputable def ordinaryVerifier (m : Machine) (C d : Nat)
    (bound : ∀ x, ∃ t ≤ C*(x.length+1)^d, ∃ b : Bool, m.Runs (m.initial x) t [b]) :
    Paper7.ReductionLanguages.Verifier where
  decider := decider m
  coefficient := 2*C
  degree := d
  halts := by
    intro x
    obtain ⟨t,ht,b,hr⟩ := bound (inputWord x)
    obtain ⟨u,hu,hs,_⟩ := decider_run x hr
    have hn : (inputWord x).length = x.1 := List.length_ofFn
    rw [hn] at ht
    exact ⟨u,hu.trans (by
      change 2*t ≤ (2*C)*(x.1+1)^d
      rw [Nat.mul_assoc]
      exact Nat.mul_le_mul_left 2 ht),hs⟩

theorem ordinaryVerifier_accepts (m : Machine) (C d : Nat)
    (bound : ∀ x, ∃ t ≤ C*(x.length+1)^d, ∃ b : Bool, m.Runs (m.initial x) t [b])
    (x : Paper7.ReductionLanguages.Input) :
    Paper7.ReductionLanguages.Accepts (ordinaryVerifier m C d bound).decider x ↔
      ∃ t, m.Runs (m.initial (inputWord x)) t [true] := by
  obtain ⟨t,_,b,hr⟩ := bound (inputWord x)
  obtain ⟨u,_,hs,hb⟩ := decider_run x hr
  change Paper7.ReductionLanguages.Accepts (decider m) x ↔ _
  constructor
  · rintro ⟨v,hv,hacc⟩
    rw [Paper7.ReductionLanguages.terminal_equal (decider m) _ v u hv hs,hb] at hacc
    exact ⟨t,hacc ▸ hr⟩
  · rintro ⟨v,hv⟩
    have he := (hr.unique hv).2
    have hb' : b = true := by simpa using he
    exact ⟨u,hs,hb.trans hb'⟩

noncomputable def clockedVerifier (p : Program) : Paper7.ReductionLanguages.Verifier :=
  ordinaryVerifier (clocked p.flatten) 6 1 (fun x => by simpa using clocked_total p.flatten x)

/-- The actual terminating Paper VII register answers the exact original
verifier query when the raw input carries the required clock prefix. -/
theorem clockedVerifier_accepts_cutoff (p : Program) (C d : Nat) (x w : Word) :
    Paper7.ReductionLanguages.Accepts (clockedVerifier p).decider
      (toSizedBits (fuelWord (requestedFuel p C d x w) (pairWord x w))) ↔
    ∃ t ≤ C*((pairWord x w).length+2)^d, p.Runs (pairWord x w) t [true] := by
  let word := fuelWord (requestedFuel p C d x w) (pairWord x w)
  have hword : inputWord (toSizedBits word) = word := fromSizedBits_toSizedBits word
  change Paper7.ReductionLanguages.Accepts (clockedVerifier p).decider (toSizedBits word) ↔ _
  unfold clockedVerifier
  rw [ordinaryVerifier_accepts,hword,← verifyAt_iff]
  obtain ⟨u,_,run⟩ := run_with_original_cutoff p C d x w
  cases run with
  | primitive run =>
    constructor
    · rintro ⟨t,hr⟩
      exact List.cons.inj (run.unique hr).2 |>.1
    · intro hb
      exact ⟨u,hb ▸ run⟩

end WidthPaper.FinalHard

#print axioms WidthPaper.FinalHard.run_with_original_cutoff
#print axioms WidthPaper.FinalHard.requestedFuel_poly
#print axioms WidthPaper.FinalHard.ordinaryVerifier_accepts
#print axioms WidthPaper.FinalHard.clockedVerifier_accepts_cutoff

