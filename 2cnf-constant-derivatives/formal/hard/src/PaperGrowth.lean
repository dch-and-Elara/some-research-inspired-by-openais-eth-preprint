import Instances
import Mathlib.Data.Nat.Log
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic.Ring

namespace WidthPaper

def Sublinear (a : Nat → Nat) : Prop :=
  ∀ j : Nat, 0 < j → ∃ L, ∀ w, L ≤ w → j * a w ≤ w

/-- A single envelope handles every supplied width at a given input size,
including a bounded width and widths oscillating with the input. -/
def exponentEnvelope (a : Nat → Nat) (W n : Nat) : Nat :=
  (Finset.range (W * Nat.log 2 (n + 2) + 1)).sup (fun w => 2^(a w))

theorem exponent_le_envelope {a : Nat → Nat} {W n w : Nat}
    (hw : w ≤ W * Nat.log 2 (n + 2)) :
    2^(a w) ≤ exponentEnvelope a W n :=
  Finset.le_sup (f := fun w => (2:Nat)^(a w)) (Finset.mem_range.mpr (Nat.lt_succ_of_le hw))

theorem exponentEnvelope_subpolynomial (a : Nat → Nat) (W : Nat) (hW : 0 < W)
    (ha : Sublinear a) : Subpolynomial (exponentEnvelope a W) := by
  intro k hk
  obtain ⟨L, hL⟩ := ha ((2*k)*W) (Nat.mul_pos (Nat.mul_pos (by decide) hk) hW)
  let M := (Finset.range L).sup a
  refine ⟨max 2 (2^(k*M)), ?_⟩
  intro n hn
  have hn₂ : 2 ≤ n := (le_max_left _ _).trans hn
  have hnM : 2^(k*M) ≤ n := (le_max_right _ _).trans hn
  have hlog : Nat.log 2 (n+2) ≤ 2 * Nat.log 2 n + 1 := by
    have h := Nat.lt_pow_succ_log_self (by decide : 1 < 2) n
    have hh : n + 2 < 2 ^ (Nat.log 2 n + 2) := by
      rw [show Nat.log 2 n + 2 = (Nat.log 2 n).succ + 1 by omega, pow_succ]
      omega
    have hlt := Nat.log_lt_of_lt_pow (b := 2) (y := n+2) (x := Nat.log 2 n + 2) (by omega) hh
    have hpos : 1 ≤ Nat.log 2 n := Nat.le_log_of_pow_le (by decide) (by simpa using hn₂)
    omega
  -- A width above L yields k*a(w) at most log2 n via the factor 2 slack.
  unfold exponentEnvelope
  have hpow : ∀ w ∈ Finset.range (W * Nat.log 2 (n + 2) + 1), (2^(a w))^k ≤ n := by
    intro w hw
    have hw' : w ≤ W * Nat.log 2 (n + 2) := by
      have := Finset.mem_range.mp hw
      omega
    by_cases h : L ≤ w
    · have hmul : W * (2 * (k*a w)) ≤ W * Nat.log 2 (n + 2) := by
        calc
          W * (2 * (k * a w)) = ((2*k)*W)*a w := by ring
          _ ≤ w := hL _ h
          _ ≤ _ := hw'
      have hbound := Nat.le_of_mul_le_mul_left hmul hW
      have he : k*a w ≤ Nat.log 2 n := by omega
      rw [← pow_mul, Nat.mul_comm (a w) k]
      exact (Nat.pow_le_pow_right (by decide) he).trans (Nat.pow_log_le_self 2 (by omega))
    · have he : a w ≤ M := Finset.le_sup (Finset.mem_range.mpr (by omega))
      rw [← pow_mul, Nat.mul_comm (a w) k]
      exact (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left k he)).trans hnM
  let widths := Finset.range (W * Nat.log 2 (n+2) + 1)
  have hne : widths.Nonempty := ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ _)⟩
  obtain ⟨w,hw,he⟩ := Finset.exists_mem_eq_sup widths hne (fun w => (2:Nat)^(a w))
  change (widths.sup (fun w => (2:Nat)^(a w)))^k ≤ n
  rw [he]
  exact hpow w hw

end WidthPaper