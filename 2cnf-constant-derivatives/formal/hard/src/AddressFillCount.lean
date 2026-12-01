import AddressWidthPlan

set_option autoImplicit false

namespace WidthPaper.ReductionComplete.Normalize

open ReadTwo FinalHard.Blocks

private def counts (base : Store 12) (capacity count : Nat) : Store 12 :=
  put (put base 3 (marks capacity)) 4 (marks count)

private def consumePair : Block 12 := (changeOne 4 .pop).seq (changeOne 3 .pop)

def unusedAddressCount : Block 12 := Block.loop (nonempty 4) consumePair

private theorem consumePair_runs (base : Store 12) (u n : Nat) :
    consumePair.Run (counts base (u+1) (n+1)) 4 (counts base u n) := by
  let s := counts base (u+1) (n+1)
  let m := counts base (u+1) n
  have a : (changeOne 4 .pop).Run s 2 m := by
    simpa only [s,m,counts,StackOp.apply,put_here,marks_cons,List.tail_cons,put_again]
      using changeOne_run (4 : Bank 12) .pop s
  have b := changeOne_run (3 : Bank 12) .pop m
  have e : put m 3 (StackOp.apply .pop (m 3)) = counts base u n := by
    funext j
    fin_cases j <;> rfl
  rw [e] at b
  exact Block.seq_run a b

theorem unusedAddressCount_runs (base : Store 12) (P n : Nat) (bound : n ≤ P) :
    unusedAddressCount.Run (counts base P n) (5*n+1) (counts base (P-n) 0) := by
  induction n generalizing P with
  | zero => simpa only [Nat.mul_zero,Nat.zero_add,Nat.sub_zero] using
      (show unusedAddressCount.Run (counts base P 0) 1 (counts base P 0) from Block.loop_done rfl)
  | succ n ih =>
    cases P with
    | zero => omega
    | succ u =>
      have go : nonempty 4 (tops (counts base (u+1) (n+1))) = true := rfl
      have step := Block.loop_step go (consumePair_runs base u n) (ih u (by omega))
      have t : 4+(5*n+1)+1 = 5*(n+1)+1 := by omega
      simpa only [t,Nat.succ_sub_succ_eq_sub] using step

theorem powerAddressCount_runs (n : Nat) :
    let k := Nat.clog 2 n
    let P := 2^k
    unusedAddressCount.Run (capacityStore n k [false]) (5*n+1)
      (put (put (capacityStore n k [false]) 3 (marks (P-n))) 4 []) := by
  dsimp only
  let base := capacityStore n (Nat.clog 2 n) [false]
  have same : counts base (2^Nat.clog 2 n) n = base := by
    funext j
    fin_cases j <;> rfl
  have result := unusedAddressCount_runs base (2^Nat.clog 2 n) n (Nat.le_pow_clog (by decide) n)
  rw [same] at result
  exact result

#print axioms powerAddressCount_runs

end WidthPaper.ReductionComplete.Normalize

