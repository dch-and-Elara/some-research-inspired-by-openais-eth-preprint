import FinalSizes
import WidthCost

open Finset CNFTrace CNFCompiler CrownCompose
namespace WidthPaper.FinalEmitter

theorem canonical_helper_bound (s : SAT3) (h : live (CanonicalTrace.source s)) :
    let p := CanonicalTrace.source s
    let B := s.word.length+2
    FirstCount (OneChecked p h) ≤ 2000*B^3 ∧
      FirstCount (ZeroChecked p h) ≤ 2000*B^3 := by
  dsimp only
  let p := CanonicalTrace.source s
  let L := s.word.length
  have hn : p.n ≤ 3*L := CanonicalTrace.source_bit_bound s
  have hq : addressWidth p ≤ L :=
    (CanonicalTrace.address_bit_bound s).trans
      ((Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr (Nat.lt_pow_self (by decide : 1 < 2)).le)
  have one := first_count_bound (OneChecked p h)
  have zero := first_count_bound (ZeroChecked p h)
  have hone : Fintype.card (AddrVars (Fin p.n) (Fin (addressWidth p))) =
      p.n*2+addressWidth p := by
    change Fintype.card ((Fin p.n × Bool) ⊕ Fin (addressWidth p)) = _
    simp
  have hzero : Fintype.card (ZeroVars (Fin p.n) (Fin (addressWidth p))) =
      p.n*2+addressWidth p+1 := by
    change Fintype.card (((Fin p.n × Bool) ⊕ Fin (addressWidth p)) ⊕ Unit) = _
    simp
  rw [hone] at one
  rw [hzero] at zero
  have h1 : (OneChecked p h).table.length ≤ 100*(L+2)^3 := one_checked_size s h
  have h0 : (ZeroChecked p h).table.length ≤ 100*(L+2)^3 := zero_checked_size s h
  have hraw : L+2 ≤ (L+2)^3 := by
    simpa only [pow_one] using Nat.pow_le_pow_right (show 1 ≤ L+2 by omega) (show 1 ≤ 3 by decide)
  have hcalc : 14*L+8+15*(100*(L+2)^3) ≤ 2000*(L+2)^3 := by omega
  change FirstCount (OneChecked p h) ≤ 2000*(L+2)^3 ∧
    FirstCount (ZeroChecked p h) ≤ 2000*(L+2)^3
  exact ⟨one.trans (by omega),zero.trans (by omega)⟩

theorem hard_output_size (s : SAT3) (h : live (CanonicalTrace.source s)) (zero : Bool) :
    (hardOutput (CanonicalTrace.source s) zero h).finite.elems.card ≤ 50000*(s.word.length+2)^3 := by
  let p := CanonicalTrace.source s
  let L := s.word.length
  let M := 2000*(L+2)^3
  have hn : p.n ≤ 3*L := CanonicalTrace.source_bit_bound s
  have hq : addressWidth p ≤ L :=
    (CanonicalTrace.address_bit_bound s).trans
      ((Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr (Nat.lt_pow_self (by decide : 1 < 2)).le)
  have hm : FirstCount (OneChecked p h) ≤ M ∧ FirstCount (ZeroChecked p h) ≤ M :=
    canonical_helper_bound s h
  have clog_le (t : Nat) : Nat.clog 2 t ≤ t :=
    (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr (Nat.lt_pow_self (by decide : 1 < 2)).le
  have hraw : L+2 ≤ (L+2)^3 := by
    simpa only [pow_one] using Nat.pow_le_pow_right (show 1 ≤ L+2 by omega) (show 1 ≤ 3 by decide)
  have hcalc : 20*M+26*L+15 ≤ 50000*(L+2)^3 := by
    change 20*(2000*(L+2)^3)+26*L+15 ≤ _
    omega
  change (hardOutput p zero h).finite.elems.card ≤ 50000*(L+2)^3
  cases zero
  · rw [one_final_card]
    have hlog := clog_le (FirstCount (OneChecked p h))
    omega
  · rw [zero_final_card]
    have hlog := clog_le (FirstCount (ZeroChecked p h))
    change 2*FirstCount (ZeroChecked p h)+(2*p.n+addressWidth p+1)+(3*p.n+1)+
      (3*(2*FirstCount (ZeroChecked p h)+p.n)+1)+
      2*(3*(2*Nat.clog 2 (FirstCount (ZeroChecked p h))+1)) ≤ _
    omega

#print axioms canonical_helper_bound
#print axioms hard_output_size

end WidthPaper.FinalEmitter
