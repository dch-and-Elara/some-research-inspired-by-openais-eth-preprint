import DispatchClause
namespace WidthPaper.ReadTwo.Complete.PhysicalScheduler
set_option autoImplicit false

/-- A common cubic envelope. The coefficient keeps the exact compiled instruction
blocks symbolic, so no timing estimate depends on the declared variable count. -/
def normalFactor : Nat := 40000+20000*dispatchFactor

theorem normal_clock_bound (L a u v e n h s : Nat)
    (parse : a ≤ 90*(L+2)^2+2) (check : u ≤ 12*(2*L)^2+22*(2*L)+9)
    (choice : v ≤ (6*L+7)*(2*L)+3*L+9*L+7)
    (erase : e ≤ 3*(L+a+u+v)+1) (fuel : n ≤ 3*L+1)
    (loopTime : h ≤ 1+n*(1440*(L+1)+16+dispatchFactor*((L+a+u+v+e)+2*L+1048*n+3)))
    (finish : s ≤ 3*(2360*(L+1))+4*L+3) :
    a+u+v+e+h+s+10 ≤ normalFactor*(L+2)^3 := by
  let g := L+2
  have gs : g ≤ g^2 := by dsimp [g]; nlinarith
  have sq : 1 ≤ g^2 := by dsimp [g]; nlinarith
  have cub : g^2 ≤ g^3 := by rw [pow_succ g 2]; exact Nat.le_mul_of_pos_right _ (by dsimp [g]; omega)
  have base : L+a+u+v+e ≤ 2000*g^2 := by dsimp [g]; nlinarith [Nat.zero_le (L^2)]
  have nf : n ≤ 3*g := by dsimp [g]; omega
  have small : (L+a+u+v+e)+2*L+1048*n+3 ≤ 6000*g^2 := by
    have hl : L ≤ g := by dsimp [g]; omega
    omega
  have mult := Nat.mul_le_mul_left dispatchFactor small
  have iter : 1440*(L+1)+16+dispatchFactor*((L+a+u+v+e)+2*L+1048*n+3) ≤
      (2000+6000*dispatchFactor)*g^2 := by
    rw [Nat.add_mul]
    have coeff : 6000*dispatchFactor*g^2 = dispatchFactor*(6000*g^2) := by ring
    rw [coeff]
    have hl : L+1 ≤ g := by dsimp [g]; omega
    omega
  have hprod := Nat.mul_le_mul nf iter
  have form : 3*g*((2000+6000*dispatchFactor)*g^2) = (6000+18000*dispatchFactor)*g^3 := by ring
  rw [form] at hprod
  have other : a+u+v+e+s+11 ≤ 15000*g^2 := by
    have hl : L+1 ≤ g := by dsimp [g]; omega
    omega
  have up := other.trans (Nat.mul_le_mul_left _ cub)
  change _ ≤ (40000+20000*dispatchFactor)*g^3
  have slack := Nat.mul_le_mul_right (g^3)
    (show 15000+(6000+18000*dispatchFactor) ≤ 40000+20000*dispatchFactor by omega)
  rw [Nat.add_mul] at slack
  omega

#print axioms normal_clock_bound
end WidthPaper.ReadTwo.Complete.PhysicalScheduler
