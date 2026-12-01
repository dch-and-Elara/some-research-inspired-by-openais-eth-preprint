import Mathlib.Data.Nat.Basic

set_option autoImplicit false

namespace WidthPaper.ReductionComplete.Normalize

def StepPolynomial (f : Nat → Nat) : Prop :=
  ∃ C k : Nat, ∀ n : Nat, f n ≤ C*(n+1)^k

namespace StepPolynomial

theorem identity : StepPolynomial id := ⟨1,1,by intro n; simp⟩

theorem constant (c : Nat) : StepPolynomial (fun _ => c) := ⟨c,0,by simp⟩

theorem add {f g : Nat → Nat} (hf : StepPolynomial f) (hg : StepPolynomial g) :
    StepPolynomial (fun n => f n+g n) := by
  obtain ⟨a,e,ap⟩ := hf
  obtain ⟨b,d,bp⟩ := hg
  refine ⟨a+b,e+d,fun n => ?_⟩
  have goalF := Nat.le_trans (ap n) (Nat.mul_le_mul_left a
    (Nat.pow_le_pow_right (by omega : 0 < n+1) (by omega : e ≤ e+d)))
  have goalG := Nat.le_trans (bp n) (Nat.mul_le_mul_left b
    (Nat.pow_le_pow_right (by omega : 0 < n+1) (by omega : d ≤ e+d)))
  rw [Nat.add_mul]
  exact Nat.add_le_add goalF goalG

theorem mul {f g : Nat → Nat} (hf : StepPolynomial f) (hg : StepPolynomial g) :
    StepPolynomial (fun n => f n*g n) := by
  obtain ⟨a,e,ap⟩ := hf
  obtain ⟨b,d,bp⟩ := hg
  refine ⟨a*b,e+d,fun n => ?_⟩
  calc
    f n*g n ≤ (a*(n+1)^e)*(b*(n+1)^d) := Nat.mul_le_mul (ap n) (bp n)
    _ = (a*b)*(n+1)^(e+d) := by rw [Nat.pow_add]; ac_rfl

end StepPolynomial

end WidthPaper.ReductionComplete.Normalize

