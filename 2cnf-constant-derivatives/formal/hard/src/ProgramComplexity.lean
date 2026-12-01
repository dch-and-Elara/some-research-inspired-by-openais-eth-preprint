import BitCost

namespace WidthPaper

theorem StackOp.length_apply_le (op : StackOp) (w : Word) :
    (op.apply w).length ≤ w.length + 1 := by
  cases op <;> simp [StackOp.apply]
  omega

theorem Machine.Runs.output_length_le {M : Machine} {s : Frame M} {time : Nat} {out : Word}
    (h : M.Runs s time out) :
    out.length ≤ (s.stack ⟨1, by omega⟩).length + time := by
  induction h with
  | halt a => omega
  | @next s q op time output act run ih =>
    have ht := (op ⟨1, by omega⟩).length_apply_le (s.stack ⟨1, by omega⟩)
    change output.length ≤ ((op ⟨1, by omega⟩).apply (s.stack ⟨1, by omega⟩)).length + time at ih
    omega

theorem Program.Runs.output_length_le {p : Program} {input out : Word} {time : Nat}
    (h : p.Runs input time out) : out.length ≤ time := by
  induction h with
  | primitive h =>
    simpa [Machine.initial] using h.output_length_le
  | «then» hq hp ihq ihp => omega

/-- Polynomial many-one reduction with a total transducer in the fixed bit
machine model. The size bound on the output follows from its actual run. -/
def PolytimeReduces (source target : Word → Prop) : Prop :=
  ∃ (p : Program) (f : Word → Word) (d : Nat),
    p.Computes f (fun x => (x.length+2)^d) ∧
    ∀ x, source x ↔ target (f x)

def lengthEnvelope (e : Nat → Nat) (d n : Nat) : Nat :=
  (Finset.range ((n+2)^d+1)).sup e

theorem le_lengthEnvelope {e : Nat → Nat} {d n m : Nat} (hm : m ≤ (n+2)^d) :
    e m ≤ lengthEnvelope e d n :=
  Finset.le_sup (Finset.mem_range.mpr (Nat.lt_succ_of_le hm))

/-- The large-length estimate uses a larger root exponent. Small target
lengths are covered by a finite maximum, including reductions with bounded
or nonmonotone output lengths. -/
theorem lengthEnvelope_power {e : Nat → Nat} {d k N : Nat}
    (he : ∀ m, N ≤ m → (e m)^(k*(2*d+1)) ≤ m) :
    ∃ T, ∀ n, T ≤ n → (lengthEnvelope e d n)^k ≤ n := by
  let small := (Finset.range N).sup e
  refine ⟨max 2 (small^k), ?_⟩
  intro n hn
  have h2 : 2 ≤ n := (le_max_left _ _).trans hn
  have hsmall : small^k ≤ n := (le_max_right _ _).trans hn
  let lengths := Finset.range ((n+2)^d+1)
  have hnonempty : lengths.Nonempty := ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ _)⟩
  obtain ⟨m,hm,heq⟩ := Finset.exists_mem_eq_sup lengths hnonempty e
  change (lengths.sup e)^k ≤ n
  rw [heq]
  by_cases h : N ≤ m
  · have hm' : m ≤ (n+2)^d := Nat.le_of_lt_succ (Finset.mem_range.mp hm)
    have hn' : n+2 ≤ n^2 := by
      rw [pow_two]
      have hmul := Nat.mul_le_mul_right n h2
      omega
    have hpow : (n+2)^d ≤ n^(2*d) := by
      rw [pow_mul]
      exact Nat.pow_le_pow_left hn' d
    apply (Nat.pow_le_pow_iff_left (show 2*d+1 ≠ 0 by omega)).mp
    rw [← pow_mul]
    exact (he m h).trans (hm'.trans (hpow.trans (Nat.pow_le_pow_right (by omega) (by omega))))
  · have hle : e m ≤ small := Finset.le_sup (Finset.mem_range.mpr (by omega))
    exact (Nat.pow_le_pow_left hle k).trans hsmall

theorem add_pipeline_bounds (base d c C e : Nat) (hb : 1 ≤ base) :
    base^d + 1 + C * base^c * 2^e ≤ (C+2) * base^(d+c) * 2^e := by
  have hd := Nat.pow_le_pow_right hb (show d ≤ d+c by omega)
  have hc := Nat.pow_le_pow_right hb (show c ≤ d+c by omega)
  let M := base^(d+c)*2^e
  have hM : 1 ≤ M := Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.pow_pos (by decide))
  have hle : base^(d+c) ≤ M :=
    Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide))
  have hterm : C * base^c * 2^e ≤ C * M := by
    rw [show C * M = C * base^(d+c) * 2^e by simp [M,Nat.mul_assoc]]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hc)
  calc
    _ ≤ M + M + C*M := Nat.add_le_add
      (Nat.add_le_add (hd.trans hle) hM) hterm
    _ = _ := by dsimp [M]; ring

theorem SUBEXP.preimage {source target : Word → Prop}
    (hred : PolytimeReduces source target) (htarget : SUBEXP target) : SUBEXP source := by
  obtain ⟨reduce, f, d, hcomp, hsem⟩ := hred
  intro k hk
  obtain ⟨solver,e,C,c,N,he,hsolve⟩ :=
    htarget (k*(2*d+1)) (Nat.mul_pos hk (by omega))
  obtain ⟨T,hT⟩ := lengthEnvelope_power he
  refine ⟨.then reduce solver,lengthEnvelope e d,C+2,d+(d+2)*c,T,hT,?_⟩
  intro x
  obtain ⟨s, hs, hrun⟩ := hcomp x
  obtain ⟨b,hb,t,ht,hdec⟩ := hsolve (f x)
  refine ⟨b,hb.trans (hsem x).symm,s+1+t,?_,.then hrun hdec⟩
  let base := x.length+2
  have hb₀ : 2 ≤ base := by simp [base]
  have hout : (f x).length ≤ base^d := hrun.output_length_le.trans hs
  have hplus : (f x).length+2 ≤ base^(d+2) := by
    rw [pow_add,pow_two]
    have hb₂ : 3 ≤ base * base := by
      have hh := Nat.mul_le_mul hb₀ hb₀
      omega
    have hp : 1 ≤ base^d := Nat.pow_pos (by omega)
    have hh := Nat.mul_le_mul_left (base^d) hb₂
    omega
  have hexp := le_lengthEnvelope (e := e) hout
  have hsol : t ≤ C * base^((d+2)*c) * 2^(lengthEnvelope e d x.length) := by
    apply ht.trans
    rw [pow_mul]
    exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hplus c))
      (Nat.pow_le_pow_right (by decide) hexp)
  exact (Nat.add_le_add (Nat.add_le_add_right hs 1) hsol).trans
    (add_pipeline_bounds base d ((d+2)*c) C _ (by omega))

/-- This is the precise compatibility claim a Cook--Levin import must supply.
The proposition is a theorem premise, with no ambient axiom or instance. -/
def SAT3PolytimeHard : Prop :=
  ∀ language : Word → Prop, NP language → PolytimeReduces language SAT3Language

theorem sat3_not_subexp (hnp : NPNotSubsetSUBEXP) (hSAT : SAT3PolytimeHard) :
    ¬ SUBEXP SAT3Language := by
  intro hs
  exact hnp fun language hl => SUBEXP.preimage (hSAT language hl) hs

end WidthPaper
