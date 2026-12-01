import Mathlib.Data.Nat.Log
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring

namespace TwoCNFWidth

/-- If a is sublinear in the supplied width and the reduction has logarithmic
width, then 2^(a(width n)) is subpolynomial. The produced width may oscillate
or remain bounded, so the bounded-width branch is explicit. -/
theorem inner_exponent_subpolynomial (a width : ℕ → ℕ) (C : ℕ) (hc : 0 < C)
    (sublinear : ∀ j : ℕ, 0 < j → ∃ L, ∀ w, L ≤ w → j * a w ≤ w)
    (logwidth : ∀ n, width n ≤ C * Nat.log 2 n) :
    ∀ k : ℕ, 0 < k → ∃ N, ∀ n ≥ N, ((2:ℕ)^(a (width n)))^k ≤ n := by
  intro k hk
  obtain ⟨L,hL⟩ := sublinear (k*C) (Nat.mul_pos hk hc)
  let M := ∑ j ∈ Finset.range L, a j
  refine ⟨2^(k*M), ?_⟩
  intro n hn
  have hnpos : 0 < n := lt_of_lt_of_le (Nat.pow_pos (by decide : 0<2)) hn
  have hfinal : k*a (width n) ≤ Nat.log 2 n := by
    by_cases h : L ≤ width n
    · have hmul : C * (k*a (width n)) ≤ C * Nat.log 2 n := by
        calc C * (k*a (width n)) = (k*C)*a (width n) := by ring
             _ ≤ width n := hL _ h
             _ ≤ _ := logwidth n
      exact Nat.le_of_mul_le_mul_left hmul hc
    · have hw : width n ∈ Finset.range L := Finset.mem_range.mpr (by omega)
      have ha : a (width n) ≤ M := Finset.single_le_sum (f:=a) (fun j _ => Nat.zero_le _) hw
      exact (Nat.mul_le_mul_left k ha).trans (Nat.le_log_of_pow_le (by decide) hn)
  rw [← pow_mul, Nat.mul_comm]
  exact (Nat.pow_le_pow_right (by decide : 0<2) hfinal).trans (Nat.pow_log_le_self 2 hnpos.ne')

#print axioms inner_exponent_subpolynomial
end TwoCNFWidth
