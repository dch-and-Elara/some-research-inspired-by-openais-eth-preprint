import ScheduleTransport
import Mathlib.Data.Nat.Log

set_option autoImplicit false

namespace WidthPaper.ReductionComplete.Normalize

open FinalHard.Blocks StackWire ReadTwo

private def halfStore (unread quotient ticks : Nat) : Store 12 :=
  fun j => if j = 0 then marks unread else if j = 2 then marks quotient
    else if j = 8 then marks ticks else []

private theorem halfPop_runs (n q k : Nat) :
    (changeOne (0 : Bank 12) .pop).Run (halfStore (n+1) q k) 2 (halfStore n q k) := by
  have r := changeOne_run (0 : Bank 12) .pop (halfStore (n+1) q k)
  have fmt : put (halfStore (n+1) q k) 0
      (StackOp.apply .pop (halfStore (n+1) q k 0)) = halfStore n q k := by
    funext j
    fin_cases j <;> rfl
  rwa [fmt] at r

private def halfStep : Block 12 :=
  (changeOne 0 .pop).seq (Block.test (nonempty 0)
    ((changeOne 0 .pop).seq (changeOne 2 (.push true))) Block.skip)

private def halfWalk : Block 12 := Block.loop (nonempty 0) halfStep

private theorem halfWalk_runs (n q k : Nat) :
    ∃ t ≤ 8*n+1, halfWalk.Run (halfStore n q k) t (halfStore 0 (q+n/2) k) := by
  cases n with
  | zero =>
    exact ⟨1,by decide,Block.loop_done rfl⟩
  | succ n =>
    have outer : nonempty (0 : Bank 12) (tops (halfStore (n+1) q k)) = true := rfl
    cases n with
    | zero =>
      have done : nonempty (0 : Bank 12) (tops (halfStore 0 q k)) = false := rfl
      have branch := Block.test_no (yes := (changeOne (0 : Bank 12) .pop).seq
        (changeOne 2 (.push true))) done (Block.skip_run (halfStore 0 q k))
      have h := Block.seq_run (halfPop_runs 0 q k) branch
      exact ⟨6,by decide,Block.loop_step outer h (Block.loop_done done)⟩
    | succ n =>
      have more : nonempty (0 : Bank 12) (tops (halfStore (n+1) q k)) = true := rfl
      have push : (changeOne (2 : Bank 12) (.push true)).Run (halfStore n q k) 2
          (halfStore n (q+1) k) := by
        have a := changeOne_run (2 : Bank 12) (.push true) (halfStore n q k)
        have fmt : put (halfStore n q k) 2 (StackOp.apply (.push true) (halfStore n q k 2)) =
            halfStore n (q+1) k := by
          funext j
          fin_cases j <;> rfl
        rwa [fmt] at a
      have branch := Block.test_yes (no := Block.skip) more (Block.seq_run (halfPop_runs n q k) push)
      have step := Block.seq_run (halfPop_runs (n+1) q k) branch
      obtain ⟨u,hu,loop⟩ := halfWalk_runs n (q+1) k
      rw [show q+1+n/2 = q+(n+2)/2 by omega] at loop
      exact ⟨_,by omega,Block.loop_step outer step loop⟩
termination_by n

private def logStep : Block 12 :=
  halfWalk.seq ((move 2 0).seq (changeOne 8 (.push true)))

private theorem logStep_runs (n k : Nat) :
    ∃ t ≤ 11*n+4, logStep.Run (halfStore n 0 k) t (halfStore (n/2) 0 (k+1)) := by
  obtain ⟨u,hu,A⟩ := halfWalk_runs n 0 k
  rw [Nat.zero_add] at A
  let a := halfStore 0 (n/2) k
  let b := halfStore (n/2) 0 k
  have B := move_run (2 : Bank 12) 0 (by decide) a
  rw [show a 2 = marks (n/2) from rfl,show a 0 = [] from rfl,marks_len,marks_rev,List.append_nil] at B
  have fmt : put (put a 2 []) 0 (marks (n/2)) = b := by
    funext j
    fin_cases j <;> rfl
  rw [fmt] at B
  have C : (changeOne (8 : Bank 12) (.push true)).Run b 2 (halfStore (n/2) 0 (k+1)) := by
    have c := changeOne_run (8 : Bank 12) (.push true) b
    have e : put b 8 ((StackOp.push true).apply (b 8)) = halfStore (n/2) 0 (k+1) := by
      funext j
      fin_cases j <;> rfl
    rwa [e] at c
  exact ⟨_,by omega,Block.seq_run A (Block.seq_run B C)⟩

private def ceilLogWalk : Block 12 := Block.loop (nonempty 0) logStep

private theorem ceilLogWalk_runs (M n k : Nat) (fit : n ≤ M) :
    ∃ t ≤ (11*M+5)*n+1, ceilLogWalk.Run (halfStore n 0 k) t
      (halfStore 0 0 (k+Nat.clog 2 (n+1))) := by
  cases n with
  | zero =>
    rw [show Nat.clog 2 (0+1) = 0 from Nat.clog_one_right 2,Nat.add_zero]
    exact ⟨1,by simp,Block.loop_done rfl⟩
  | succ n =>
    let m := n+1
    have go : nonempty (0 : Bank 12) (tops (halfStore m 0 k)) = true := rfl
    obtain ⟨u,hu,A⟩ := logStep_runs m k
    obtain ⟨v,hv,B⟩ := ceilLogWalk_runs M (m/2) (k+1) (by dsimp [m]; omega)
    have eq : Nat.clog 2 (m+1) = Nat.clog 2 (m/2+1)+1 := by
      rw [Nat.clog_of_two_le (by decide : 1 < 2) (show 2 ≤ m+1 by dsimp [m]; omega)]
      rw [show (m+1+2-1)/2 = m/2+1 by omega]
    have after : k+1+Nat.clog 2 (m/2+1) = k+Nat.clog 2 (m+1) := by rw [eq]; omega
    rw [after] at B
    have all := Block.loop_step go A B
    refine ⟨u+v+1,?_,all⟩
    have large : m/2+1 ≤ m := by dsimp only [m]; omega
    have budget := Nat.mul_le_mul_left (11*M+5) large
    rw [Nat.mul_add,Nat.mul_one] at budget
    change u+v+1 ≤ (11*M+5)*m+1
    omega
termination_by n
decreasing_by omega

/-- The actual number of bit positions in the first crown. For a helper
count m, the machine discards one mark, halves the remaining marks
to zero, and counts the halving rounds. -/
def crownLog : Block 12 := (changeOne 0 .pop).seq ceilLogWalk

theorem crownLog_runs (m acc : Nat) :
    ∃ t ≤ (11*m+5)*m+3, crownLog.Run (halfStore m 0 acc) t
      (halfStore 0 0 (acc+Nat.clog 2 m)) := by
  cases m with
  | zero =>
    have no : nonempty (0 : Bank 12) (tops (halfStore 0 0 acc)) = false := rfl
    have a : (changeOne (0 : Bank 12) .pop).Run (halfStore 0 0 acc) 2 (halfStore 0 0 acc) := by
      have h := changeOne_run (0 : Bank 12) .pop (halfStore 0 0 acc)
      have f : put (halfStore 0 0 acc) 0 (StackOp.apply .pop (halfStore 0 0 acc 0)) =
          halfStore 0 0 acc := by
        funext j
        fin_cases j <;> rfl
      rwa [f] at h
    rw [Nat.clog_zero_right,Nat.add_zero]
    exact ⟨3,by decide,Block.seq_run a (Block.loop_done no)⟩
  | succ m =>
    obtain ⟨u,hu,A⟩ := ceilLogWalk_runs (m+1) m acc (Nat.le_succ _)
    have inc := Nat.mul_le_mul_left (11*(m+1)+5) (Nat.le_succ m)
    refine ⟨2+u,?_,Block.seq_run (halfPop_runs m 0 acc) A⟩
    let cap := (11*(m+1)+5)*(m+1)
    have ucap : u ≤ cap+1 := hu.trans (Nat.add_le_add_right inc 1)
    change 2+u ≤ cap+3
    omega

#print axioms crownLog_runs

end WidthPaper.ReductionComplete.Normalize

