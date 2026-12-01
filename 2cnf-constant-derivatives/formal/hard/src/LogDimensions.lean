import OutputSize

open CNFTrace

namespace WidthPaper.FinalEmitter

/-- Concrete logarithmic bound for the two crowns. L is the raw encoded
SAT3 length, before canonicalization or variable reindexing. -/
theorem log_of_helper_bound (m L : Nat) (h : m ≤ 2000*(L+2)^3) :
    Nat.clog 2 m ≤ 11+3*(Nat.log 2 (L+2)+1) := by
  apply (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr
  have hL : L+2 ≤ 2^(Nat.log 2 (L+2)+1) :=
    (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (L+2)).le
  calc
    m ≤ 2000*(L+2)^3 := h
    _ ≤ 2^11 * (2^(Nat.log 2 (L+2)+1))^3 :=
      Nat.mul_le_mul (by decide) (Nat.pow_le_pow_left hL 3)
    _ = 2^(11+3*(Nat.log 2 (L+2)+1)) := by
      rw [← Nat.pow_mul, ← Nat.pow_add, Nat.mul_comm (Nat.log 2 (L+2)+1) 3]

theorem canonical_crown_logs (s : WidthPaper.SAT3) (h : live (WidthPaper.CanonicalTrace.source s)) :
    let p := WidthPaper.CanonicalTrace.source s
    let u := Nat.log 2 (s.word.length+2)+1
    Nat.clog 2 (FirstCount (OneChecked p h)) ≤ 11+3*u ∧
    Nat.clog 2 (FirstCount (ZeroChecked p h)) ≤ 11+3*u ∧
    addressWidth p ≤ u := by
  dsimp only
  obtain ⟨h₁,h₀⟩ := canonical_helper_bound s h
  refine ⟨log_of_helper_bound _ _ h₁,log_of_helper_bound _ _ h₀,?_⟩
  apply (WidthPaper.CanonicalTrace.address_bit_bound s).trans
  apply (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr
  have hL := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (s.word.length+2)
  omega

#print axioms canonical_crown_logs

end WidthPaper.FinalEmitter
