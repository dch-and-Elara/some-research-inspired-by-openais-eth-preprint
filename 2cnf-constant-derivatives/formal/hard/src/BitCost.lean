import PaperGrowth

namespace WidthPaper

theorem encoded_solver_bound (a : Nat → Nat) {C d W n p : Nat} (x : PathInstance)
    (hlen : x.word.length + 2 ≤ (n+2)^p)
    (hw : x.width ≤ W * Nat.log 2 (n+2)) :
    TargetBound a C d x ≤ C * (n+2)^(p*d) * 2^(exponentEnvelope a W n) := by
  have hlen' : (x.word.length + 2)^d ≤ (n+2)^(p*d) := by
    rw [pow_mul]
    exact Nat.pow_le_pow_left hlen d
  have he : 2^(2^(a x.width)) ≤ 2^(exponentEnvelope a W n) :=
    Nat.pow_le_pow_right (by decide) (exponent_le_envelope hw)
  exact Nat.mul_le_mul (Nat.mul_le_mul_left C hlen') he

end WidthPaper
