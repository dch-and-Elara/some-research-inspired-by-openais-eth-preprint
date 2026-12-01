import AddressRankReader

set_option autoImplicit false

namespace WidthPaper.ReductionComplete.Normalize

open ReadTwo FinalHard.Blocks

/-- Double the unary capacity without any arithmetic operation in
finite control. The two temporary copies occupy distinct banks. -/
def doubleCapacity : Block 12 :=
  (countInto 3 [7,8]).seq ((move 7 3).seq (move 8 3))

theorem doubleCapacity_runs (s : Store 12) (n : Nat)
    (h : s 3 = marks n) (z₇ : s 7 = []) (z₈ : s 8 = []) :
    doubleCapacity.Run s (9*n+3) (put s 3 (marks (2*n))) := by
  let m := counted 3 [7,8] s
  let q := put (put m 7 []) 3 (marks n)
  have count := countInto_run (3 : Bank 12) [7,8] s
  rw [h,marks_len] at count
  have e₇ : m 7 = marks n := by
    change counted 3 [7,8] s 7 = marks n
    rw [counted_target 3 7 [7,8] s (by decide) (by decide),h,marks_len,z₇,List.append_nil]
  have e₈ : m 8 = marks n := by
    change counted 3 [7,8] s 8 = marks n
    rw [counted_target 3 8 [7,8] s (by decide) (by decide),h,marks_len,z₈,List.append_nil]
  have first := move_run (k:=12) 7 3 (by decide) m
  rw [e₇,show m 3 = [] from counted_source ..,marks_len,marks_rev,List.append_nil] at first
  have last := move_run (k:=12) 8 3 (by decide) q
  have q₈ : q 8 = marks n := e₈
  rw [q₈,show q 3 = marks n from put_here ..,marks_len,marks_rev,marks_concat] at last
  have e : put (put q 8 []) 3 (marks (n+n)) = put s 3 (marks (2*n)) := by
    rw [show n+n = 2*n by omega]
    funext j
    fin_cases j <;> first | rfl | exact z₇.symm | exact z₈.symm
  rw [e] at last
  have joined := Block.seq_run count (Block.seq_run first last)
  have cost : 3*n+1+(3*n+1+(3*n+1)) = 9*n+3 := by omega
  rwa [cost] at joined

#print axioms doubleCapacity_runs

end WidthPaper.ReductionComplete.Normalize

