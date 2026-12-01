import ScheduleTruthRows
import StackArithmetic

set_option autoImplicit false

namespace WidthPaper.ReductionComplete.Normalize

open ReadTwo FinalHard.Blocks StackWire

def productStore (fuel factor value : Nat) : Store 12 :=
  fun j => if j = 0 then marks fuel else if j = 3 then marks factor
    else if j = 8 then marks value else []

def unaryProduct : Block 12 := accumulate 3 0 8 9

theorem unaryProduct_runs (n b v : Nat) :
    unaryProduct.Run (productStore n b v) ((6*b+5)*n+1) (productStore 0 b (n*b+v)) := by
  let s := productStore n b v
  have p := accumulate_run (a := (3 : Bank 12)) (b := 0) (acc := 8) (tmp := 9)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) s b n rfl rfl rfl
  have e : put (put s 0 []) 8 (marks (n*b) ++ s 8) = productStore 0 b (n*b+v) := by
    rw [show s 8 = marks v from rfl,marks_concat]
    funext j
    fin_cases j <;> rfl
  rw [e,Nat.mul_comm n (6*b+5)] at p
  exact p

def signedBudgetBlock (zero : Bool) : Block 12 :=
  if zero then unaryProduct else (changeOne 3 .pop).seq unaryProduct

/-- Perform the budget arithmetic for the zero target and the one target
on the same stack model used by the layout blocks. Bank 8 receives the
budget in marks. -/
theorem signedBudgetBlock_runs (zero : Bool) (N B K : Nat) :
    ∃ t ≤ (6*B+5)*(N+K)+3,
      (signedBudgetBlock zero).Run (productStore (if zero then K else N) B (if zero then 0 else K)) t
        (productStore 0 (if zero then B else B-1)
          (if zero then B*K else N*B-N+K)) := by
  cases zero
  · let s := productStore N B K
    let q := productStore N (B-1) K
    have first := changeOne_run (3 : Bank 12) .pop s
    have fmt : put s 3 (StackOp.apply .pop (s 3)) = q := by
      cases B <;> funext j <;> fin_cases j <;> rfl
    rw [fmt] at first
    have second := unaryProduct_runs N (B-1) K
    have ar : N*(B-1)+K = N*B-N+K := by rw [Nat.mul_sub_left_distrib,Nat.mul_one]
    rw [ar] at second
    have m := Nat.mul_le_mul (show 6*(B-1)+5 ≤ 6*B+5 by omega) (Nat.le_add_right N K)
    exact ⟨_,by omega,Block.seq_run first second⟩
  · have first := unaryProduct_runs K B 0
    rw [Nat.add_zero,Nat.mul_comm K B] at first
    have m := Nat.mul_le_mul_left (6*B+5) (Nat.le_add_left K N)
    exact ⟨_,by omega,first⟩

#print axioms unaryProduct_runs
#print axioms signedBudgetBlock_runs

end WidthPaper.ReductionComplete.Normalize


