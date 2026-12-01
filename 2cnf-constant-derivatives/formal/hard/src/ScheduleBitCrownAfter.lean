import ScheduleBitRectLoop
import SchedulePullBackward
import StackArithmetic

set_option autoImplicit false

namespace WidthPaper.ReductionComplete.Normalize

open FinalHard.Blocks StackWire ReadTwo FinalTail

open private WidthPaper.ReductionComplete.Normalize.endpointWire from ScheduleRectangleEdges

private abbrev tape := WidthPaper.ReductionComplete.Normalize.endpointWire

private def loopPulls {d : Nat} (start bits edges : Bank d) :
    List (BankPull d 114 (rectLoopBank 9)) :=
  [⟨bits,rectLoopBank 0,by decide⟩,⟨start,rectLoopBank 3,by decide⟩,
   ⟨edges,rectLoopBank 8,by decide⟩]

def bitCrownAfter {d : Nat} (start bits markers helpers edges : Bank d) : Block (d+116) :=
  (pullPlan (rectLoopBank 9) (loopPulls start bits edges)).seq
    ((pullBackward markers (rectLoopBank 4) (rectLoopBank 6) (rectLoopBank 9)).seq
      ((pullBackward helpers (rectLoopBank 5) (rectLoopBank 6) (rectLoopBank 9)).seq
        (liftBlock (nextBanks d 114) ((pushMarks (rectLoopBank 3) 3).seq bitRectLoop))))

private theorem blankFrame : rectLoopFrame (fun _ : Bank 12 => []) = fun _ => [] := by
  funext j
  simp only [rectLoopFrame,twoStores]
  split
  · split <;> rfl
  · rfl

set_option maxHeartbeats 2200000 in
/-- Start after the initial rectangle, using its anchor and the
materialized endpoint tapes to run all rank-bit rectangles. -/
theorem bitCrownAfter_runs {d : Nat} (s : Store d) (start bits markers helpers edges : Bank d)
    (a n M L : Nat) (ms hs : List Nat) (old : Word)
    (ha : s start = marks a) (hn : s bits = marks n)
    (hm : s markers = (tape ms).reverse) (hh : s helpers = (tape hs).reverse) (he : s edges = old)
    (size : a+3+6*n ≤ M) (nb : n ≤ M) (ml : ms.length ≤ M) (hl : hs.length ≤ M)
    (mv : ∀ x ∈ ms, x ≤ a+3) (hv : ∀ x ∈ hs, x ≤ a+3)
    (len : old.length+2*n*bitRectangleBudget M 0 ≤ L) :
    ∃ t ≤ (2*rectLoopStepBudget M L+5)*n+1+
        6*(a+n+old.length)+9*((tape ms).length+(tape hs).length)+20,
      (bitCrownAfter start bits markers helpers edges).Run (twoStores s (fun _ : Bank 114 => [])) t
        (twoStores s (rectLoopFrame (rectLoopStore 0 (a+3+6*n) n ms hs
          ((rectStream (a+3) (bitRects ms hs (ids 0 n))).reverse++old)))) := by
  let blank : Store 114 := fun _ => []
  let plan := loopPulls start bits edges
  let z := rectLoopFrame (rectLoopStore n a 0 [] [] old)
  let p := rectLoopFrame (rectLoopStore n a 0 ms [] old)
  let q := rectLoopFrame (rectLoopStore n a 0 ms hs old)
  have A := pullPlan_runs (rectLoopBank 9) plan s blank rfl
  have shape : pulledStore plan s blank = z := by
    change pulledStore plan s (fun _ => []) = z
    rw [← blankFrame]
    simp only [plan,loopPulls,pulledStore,List.foldl_cons,List.foldl_nil,ha,hn,he,rectLoopFrame,rectLoopBank,
      twoStores_put_first,twoStores_left]
    congr 2
    funext k
    fin_cases k <;> first | rfl | exact List.append_nil _
  have clocks : pullPlanTime plan s = 6*(a+n+old.length)+7 := by
    simp only [plan,loopPulls,pullPlanTime,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,ha,hn,he,marks_len]
    omega
  rw [shape,clocks] at A
  have B := pullBackward_runs markers (rectLoopBank 4) (rectLoopBank 6) (rectLoopBank 9)
    (by decide) (by decide) s z rfl rfl
  have C := pullBackward_runs helpers (rectLoopBank 5) (rectLoopBank 6) (rectLoopBank 9)
    (by decide) (by decide) s p rfl rfl
  have fmt (m h : List Nat) :
      put (rectLoopFrame (rectLoopStore n a 0 m [] old)) (rectLoopBank 5) (tape h) =
        rectLoopFrame (rectLoopStore n a 0 m h old) := by
    simp only [rectLoopFrame,rectLoopBank,twoStores_put_first]
    congr 2
    funext j
    fin_cases j <;> rfl
  have markFmt : put z (rectLoopBank 4) (tape ms) = p := by
    simp only [z,p,rectLoopFrame,rectLoopBank,twoStores_put_first]
    congr 2
    funext j
    fin_cases j <;> rfl
  simp only [hm,hh,List.reverse_reverse,List.length_reverse,show z (rectLoopBank 4) = [] from rfl,
    show p (rectLoopBank 5) = [] from rfl,List.append_nil,markFmt,show put p (rectLoopBank 5) (tape hs) = q from fmt ms hs]
    at B C
  have D := pushMarks_run (rectLoopBank 3) 3 q
  have num : q (rectLoopBank 3) = marks a :=
    (twoStores_left _ _ _).trans ((twoStores_left _ _ _).trans rfl)
  rw [num,marks_concat,Nat.add_comm 3 a] at D
  have advance : put q (rectLoopBank 3) (marks (a+3)) =
      rectLoopFrame (rectLoopStore n (a+3) 0 ms hs old) := by
    simp only [q,rectLoopFrame,rectLoopBank,twoStores_put_first]
    congr 2
    funext j
    fin_cases j <;> rfl
  rw [advance] at D
  obtain ⟨t,ht,E⟩ := bitRectLoop_runs n (a+3) 0 M L ms hs old size (by omega) ml hl mv hv len
  rw [Nat.zero_add] at E
  exact ⟨_,by omega,Block.seq_run A (Block.seq_run B (Block.seq_run C
    (lift_next_run s (Block.seq_run D E))))⟩

#print axioms bitCrownAfter_runs

end WidthPaper.ReductionComplete.Normalize
