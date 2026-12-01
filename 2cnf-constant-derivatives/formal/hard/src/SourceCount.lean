import GateCount
import Mathlib.Tactic.Linarith

namespace WidthPaper.FinalEmitter

open CNFTrace

theorem canonical_schedule_cubic (s : SAT3)
    (h : 0 < (normalized (CanonicalTrace.source s)).length) (zero : Bool) :
    (Emitter.scheduledNet (CanonicalTrace.source s) zero h).gates.size ≤
      100 * (s.word.length+2)^3 := by
  let p := CanonicalTrace.source s
  let L := s.word.length
  let d := addressWidth p
  have hn : p.n ≤ 3*L := CanonicalTrace.source_bit_bound s
  have hpow : 2^d ≤ 2*L := (CanonicalTrace.padded_count_bound s h).2
  have hd : d ≤ L := by
    apply (CanonicalTrace.address_bit_bound s).trans
    apply (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr
    exact (Nat.lt_pow_self (by decide : 1 < 2)).le
  have hcharge : scanCharge d ≤ (2*L+2)*(2*L) := by
    exact Nat.mul_le_mul (by omega) hpow
  have hfactor : (10+2*scanCharge d)*p.n ≤ (10+2*((2*L+2)*(2*L)))*(3*L) :=
    Nat.mul_le_mul (by omega) hn
  have hcalc : 6+L+(10+2*((2*L+2)*(2*L)))*(3*L) ≤ 100*(L+2)^3 := by
    nlinarith
  change (Emitter.scheduledNet p zero h).gates.size ≤ 100*(L+2)^3
  have hg : (Emitter.scheduledNet p false h).gates.size ≤ 3+(8+2*scanCharge d)*p.n ∧
      (Emitter.scheduledNet p true h).gates.size ≤ 6+d+(10+2*scanCharge d)*p.n :=
    scheduled_gate_sizes s h
  cases zero
  · have hf : (8+2*scanCharge d)*p.n ≤ (10+2*scanCharge d)*p.n :=
      Nat.mul_le_mul_right _ (by omega)
    exact hg.1.trans (by omega)
  · exact hg.2.trans (by omega)

end WidthPaper.FinalEmitter
