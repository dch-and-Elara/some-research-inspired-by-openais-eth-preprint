import ScheduleTransport
import StackArithmetic
import TailFields

set_option autoImplicit false

namespace WidthPaper.ReductionComplete.Normalize

open FinalHard.Blocks StackWire ReadTwo

def padStore (fuel pad : Nat) : Store 12 :=
  fun j => if j = 0 then marks fuel else if j = 8 then marks pad else []

private theorem writePadding_runs (x : Nat) :
    (pushMarks (8 : Bank 12) x).Run (padStore 0 0) (2*x+1) (padStore 0 x) := by
  have A := pushMarks_run (8 : Bank 12) x (padStore 0 0)
  have fmt : put (padStore 0 0) 8 (marks x++padStore 0 0 8) = padStore 0 x := by
    rw [show padStore 0 0 8 = [] from rfl,List.append_nil]
    funext j
    fin_cases j <;> rfl
  rwa [fmt] at A

private def parityStep : Block 12 :=
  (changeOne 0 .pop).seq
    (Block.test (nonempty 0) (changeOne 0 .pop) (changeOne 1 (.push true)))

private def parityWalk : Block 12 := Block.loop (nonempty 0) parityStep

private theorem parityWalk_runs (n : Nat) :
    ∃ t ≤ 6*n+1, parityWalk.Run (padStore n 0) t
      (put (padStore 0 0) 1 (marks (n%2))) := by
  cases n with
  | zero =>
    have e : put (padStore 0 0) 1 (marks (0%2)) = padStore 0 0 := by
      funext j
      fin_cases j <;> rfl
    rw [e]
    exact ⟨1,by decide,Block.loop_done rfl⟩
  | succ n =>
    cases n with
    | zero =>
      let a := padStore 1 0
      let b := padStore 0 0
      let c := put b 1 (marks 1)
      have P : (changeOne (0 : Bank 12) .pop).Run a 2 b := by
        have r := changeOne_run (0 : Bank 12) .pop a
        have e : put a 0 (StackOp.apply .pop (a 0)) = b := by
          funext j
          fin_cases j <;> rfl
        rwa [e] at r
      have Q : (changeOne (1 : Bank 12) (.push true)).Run b 2 c := changeOne_run ..
      have X : nonempty (0 : Bank 12) (tops b) = false := rfl
      have Y : nonempty (0 : Bank 12) (tops a) = true := rfl
      have Z : nonempty (0 : Bank 12) (tops c) = false := rfl
      exact ⟨7,by decide,Block.loop_step Y
        (Block.seq_run P (Block.test_no (yes := changeOne 0 .pop) X Q))
        (Block.loop_done Z)⟩
    | succ n =>
      let a := padStore (n+2) 0
      let b := padStore (n+1) 0
      let c := padStore n 0
      have P : (changeOne (0 : Bank 12) .pop).Run a 2 b := by
        have r := changeOne_run (0 : Bank 12) .pop a
        have e : put a 0 (StackOp.apply .pop (a 0)) = b := by
          funext j
          fin_cases j <;> rfl
        rwa [e] at r
      have Q : (changeOne (0 : Bank 12) .pop).Run b 2 c := by
        have r := changeOne_run (0 : Bank 12) .pop b
        have e : put b 0 (StackOp.apply .pop (b 0)) = c := by
          funext j
          fin_cases j <;> rfl
        rwa [e] at r
      have X : nonempty (0 : Bank 12) (tops b) = true := rfl
      have Y : nonempty (0 : Bank 12) (tops a) = true := rfl
      obtain ⟨v,hv,T⟩ := parityWalk_runs n
      have all := Block.loop_step Y
        (Block.seq_run P (Block.test_yes (no := changeOne 1 (.push true)) X Q)) T
      have e : n%2 = (n+2)%2 := by omega
      rw [e] at all
      exact ⟨_,by omega,all⟩
termination_by n

private def finishPadding : Block 12 :=
  Block.test (nonempty 1) (changeOne 1 .pop) (pushMarks 8 3)

private theorem finishPadding_runs (n : Nat) :
    ∃ t ≤ 8, finishPadding.Run (put (padStore 0 0) 1 (marks (n%2))) t
      (padStore 0 (if n%2 = 0 then 3 else 0)) := by
  by_cases h : n%2 = 0
  · rw [h,if_pos rfl]
    have eq : put (padStore 0 0) 1 (marks 0) = padStore 0 0 := by
      funext j
      fin_cases j <;> rfl
    rw [eq]
    have y : nonempty (1 : Bank 12) (tops (padStore 0 0)) = false := rfl
    exact ⟨8,le_rfl,Block.test_no (yes := changeOne 1 .pop) y (writePadding_runs 3)⟩
  · have n₁ : n%2 = 1 := by omega
    rw [if_neg h,n₁]
    let s := put (padStore 0 0) 1 (marks 1)
    have y : nonempty (1 : Bank 12) (tops s) = true := rfl
    have C := changeOne_run (1 : Bank 12) .pop s
    have eq : put s 1 (StackOp.apply .pop (s 1)) = padStore 0 0 := by
      funext j
      fin_cases j <;> rfl
    rw [eq] at C
    exact ⟨3,by decide,Block.test_yes (no := pushMarks 8 3) y C⟩

private def paddingNonempty : Block 12 :=
  (changeOne 0 .pop).seq (Block.test (nonempty 0)
    ((changeOne 0 .pop).seq (parityWalk.seq finishPadding))
    (pushMarks 8 2))

def crownPadding : Block 12 :=
  Block.test (nonempty 0) paddingNonempty (pushMarks 8 3)

/-- Compute the three-way padding rule on the physical unary helper count.
The row of original helper candidates is consumed during the parity scan. -/
theorem crownPadding_runs (n : Nat) :
    ∃ t ≤ 6*n+16, crownPadding.Run (padStore n 0) t (padStore 0 (CNFTrace.padCount n)) := by
  cases n with
  | zero =>
    have done : nonempty (0 : Bank 12) (tops (padStore 0 0)) = false := rfl
    exact ⟨8,by decide,Block.test_no (yes := paddingNonempty) done (writePadding_runs 3)⟩
  | succ n =>
    have A := changeOne_run (0 : Bank 12) .pop (padStore (n+1) 0)
    have eq : put (padStore (n+1) 0) 0 (StackOp.apply .pop (padStore (n+1) 0 0)) = padStore n 0 := by
      funext j
      fin_cases j <;> rfl
    rw [eq] at A
    have y : nonempty (0 : Bank 12) (tops (padStore (n+1) 0)) = true := rfl
    cases n with
    | zero =>
      have no : nonempty (0 : Bank 12) (tops (padStore 0 0)) = false := rfl
      have all := Block.test_yes (no := pushMarks 8 3) y (Block.seq_run A
        (Block.test_no (yes := (changeOne 0 .pop).seq (parityWalk.seq finishPadding)) no (writePadding_runs 2)))
      exact ⟨9,by decide,all⟩
    | succ n =>
      have Y : nonempty (0 : Bank 12) (tops (padStore (n+1) 0)) = true := rfl
      have C := changeOne_run (0 : Bank 12) .pop (padStore (n+1) 0)
      have fmt : put (padStore (n+1) 0) 0 (StackOp.apply .pop (padStore (n+1) 0 0)) = padStore n 0 := by
        funext j
        fin_cases j <;> rfl
      rw [fmt] at C
      obtain ⟨u,hu,T⟩ := parityWalk_runs n
      obtain ⟨v,hv,E⟩ := finishPadding_runs n
      have all := Block.test_yes (no := pushMarks 8 3) y
        (Block.seq_run A (Block.test_yes (no := pushMarks 8 2) Y 
          (Block.seq_run C (Block.seq_run T E))))
      have e : CNFTrace.padCount (n+2) = if n%2 = 0 then 3 else 0 := by
        unfold CNFTrace.padCount
        rw [show (n+2)%2 = n%2 by omega]
        by_cases h : n%2 = 0
        · simp [h]
        · simp [h,show n+2 ≠ 1 by omega]
      rw [e]
      exact ⟨_,by omega,all⟩

#print axioms crownPadding_runs

end WidthPaper.ReductionComplete.Normalize

