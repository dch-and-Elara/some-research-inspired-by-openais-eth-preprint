import SignedLiveCopyBounds
import SignedClockTransport
import SignedPhysicalEdgeCount

set_option autoImplicit false

namespace WidthPaper.ReductionComplete.Normalize

open FinalHard.Blocks StackWire ReadTwo SignedLift

private def prepareEnterBounds : Block 86 :=
  liftBlock (firstBanks 34 50) liveCopyBounds

private def acquireEnterDeadline : Block 86 :=
  liftBlock (firstBanks 44 40) (deadlineAfter (d:=16) 16 12 15 5)

def liveEnterTick : Block 86 :=
  prepareEnterBounds.seq (acquireEnterDeadline.seq (liftBlock clockEmbedding clockFromDeadline))

private theorem widenEnterBounds (a : Store 16) :
    @twoStores 34 50 (twoStores a (emptyStore 16)) (emptyStore 50) =
      twoStores a (emptyStore 68) := by
  funext i
  by_cases h : i.val < 18
  · have p : i.val < 36 := by omega
    simp [twoStores,h,p]
  · by_cases p : i.val < 36 <;> simp [twoStores,h,p,emptyStore]

private theorem widenEnterDeadline (a : Store 16) :
    @twoStores 44 40 (twoStores a (emptyStore 26)) (emptyStore 40) =
      twoStores a (emptyStore 68) := by
  funext i
  by_cases h : i.val < 18
  · have p : i.val < 46 := by omega
    simp [twoStores,h,p]
  · by_cases p : i.val < 46 <;> simp [twoStores,h,p,emptyStore]

private theorem exactBoundsRegs (a : Store 12) (b : Store 2) (lo hi : Nat) :
    updateCopyBounds (twoStores a b) lo hi =
      twoStores (put a 12 (marks lo)) (put b 1 (marks hi)) := by
  change put (put (twoStores a b) (firstBanks 12 2 12) (marks lo))
    (nextBanks 12 2 1) (marks hi) = _
  rw [twoStores_put_first,twoStores_put_next]

def liveEnterCost (bs : List (List Nat)) (EW MW N B v j D M T : Nat) : Nat :=
  let U := T+(M+2)+(N*B+1)
  copyBoundsBudget v B j + deadlineAfterBudget MW M (v*B+j) ((v+1)*B) (N*B) +
    (selectClockBudget bs EW N v D M+tickAfterBudget U U U U U)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3300000 in
/-- With the original counted edge tape, three retained clock dimensions,
the actual old tapes and the live loop indices, compute the exact entry
tick on one ordinary run. The copy addresses, matching deadline, old host
and branch choice are calculated by this run, not included in the input. -/
theorem liveEnterTick_runs (a : Store 12) (b : Store 2)
    (old : PathInstance) (path : old.ValidPath) (unit : old.UnitFree)
    {L S Δ : Nat} (hS : 2≤S) (fit : ∀ v, degree (oldSorted old path) v ≤ Δ)
    (size : L+1=block S Δ) (v : Fin old.n) (j : Fin (L+1))
    (bags : a 0 = (bagTable (numericBags old)).reverse)
    (edges : a 1 = (positiveRowsWire (scheduledEdges old path)).reverse)
    (rj : a 2 = marks j.val) (rv : a 3 = marks v.val)
    (rM : a 4 = marks (oldSorted old path).length)
    (h5 : a 5 = []) (h6 : a 6 = []) (h7 : a 7 = []) (h8 : a 8 = []) (h9 : a 9 = [])
    (w : a 10 = marks ((oldSorted old path).length+2))
    (f : a 11 = marks (old.n*(L+1)+1)) (h12 : a 12 = [])
    (rB : b 0 = marks (L+1)) (hi : b 1 = [])
    (matching : b 2 = (numericCNFWire (matchingRows ((oldSorted old path).map bareEdgeIds) (L+1) S)).reverse) :
    let E := oldSorted old path
    let H := hostsFromOldBags (oldEdges old) (oldBagsOf old) (oldBagsOf_cover old path)
      (oldEdges_loopless old unit)
    let D := deadline hS fit size v j
    let low := v.val*(L+1)+j.val
    let high := (v.val+1)*(L+1)
    let site := clockSite hS fit size H v j
    let out := put (put (put (put (put a 12 (marks low)) 5 (marks D)) 6 (marks site.1))
      7 (marks site.2)) 13 (marks (enterTick hS fit size H v j).val++a 13)
    ∃ t ≤ liveEnterCost (numericBags old) (positiveRowsWire (scheduledEdges old path)).length
        (b 2).length old.n (L+1) v.val j.val D E.length old.bags.length,
      liveEnterTick.Run (twoStores (twoStores a b) (emptyStore 68)) t
        (twoStores (twoStores out (put b 1 (marks high))) (emptyStore 68)) := by
  dsimp only
  let s : Store 16 := twoStores a b
  let E := oldSorted old path
  let H := hostsFromOldBags (oldEdges old) (oldBagsOf old) (oldBagsOf_cover old path)
    (oldEdges_loopless old unit)
  let D := deadline hS fit size v j
  let low := v.val*(L+1)+j.val
  let high := (v.val+1)*(L+1)
  let p := put a 12 (marks low)
  let r := put b 1 (marks high)
  let q : Store 16 := twoStores p r
  have fj : s 2 = marks j.val := (twoStores_left ..).trans rj
  have fv : s 3 = marks v.val := (twoStores_left ..).trans rv
  have fB : s 14 = marks (L+1) := (twoStores_right ..).trans rB
  have fl : s 12 = [] := (twoStores_left ..).trans h12
  have fh : s 15 = [] := (twoStores_right ..).trans hi
  have f9 : s 9 = [] := (twoStores_left ..).trans h9
  obtain ⟨ta,hA,A⟩ := liveCopyBounds_runs s v.val (L+1) j.val fv fB fj fl fh f9
  rw [exactBoundsRegs] at A
  have A' := lift_first_run (emptyStore 50) A
  rw [widenEnterBounds,widenEnterBounds] at A'
  have atMatching : q 16 = b 2 :=
    (@twoStores_right 12 2 p r 2).trans (put_other _ (by decide) _)
  have atLow : q 12 = marks low := (@twoStores_left 12 2 p r 12).trans (put_here ..)
  have atHigh : q 15 = marks high := (@twoStores_right 12 2 p r 1).trans (put_here ..)
  have atD : q 5 = [] :=
    (@twoStores_left 12 2 p r 5).trans ((put_other _ (by decide) _).trans h5)
  obtain ⟨tb,hB,B⟩ := deadlineAfter_exact q 16 12 15 5 E hS fit size v j (old.n*(L+1))
    (atMatching.trans matching) atLow atHigh le_rfl
  try dsimp only at B hB
  rw [atMatching] at hB
  rw [atD,List.append_nil,show put q 5 (marks D) = twoStores (put p 5 (marks D)) r from @twoStores_put_first 12 2 p r 5 (marks D)] at B
  have B' := lift_first_run (emptyStore 40) B
  rw [widenEnterDeadline,widenEnterDeadline] at B'
  let g := put p 5 (marks D)
  have keep (i : Bank 12) (ne : i ≠ 5) (ne' : i ≠ 12) : g i = a i :=
    (put_other _ ne _).trans (put_other _ ne' _)
  have tx : g 5 = marks D := put_here ..
  have mr : g 12 = marks low := (put_other _ (by decide) _).trans (put_here ..)
  obtain ⟨tc,hC,C⟩ := clockFromDeadline_runs g old path unit hS fit size v j
    ((keep 0 (by decide) (by decide)).trans bags) ((keep 1 (by decide) (by decide)).trans edges)
    ((keep 2 (by decide) (by decide)).trans rj) ((keep 3 (by decide) (by decide)).trans rv)
    ((keep 4 (by decide) (by decide)).trans rM) tx
    ((keep 6 (by decide) (by decide)).trans h6) ((keep 7 (by decide) (by decide)).trans h7)
    ((keep 8 (by decide) (by decide)).trans h8) ((keep 9 (by decide) (by decide)).trans h9)
    ((keep 10 (by decide) (by decide)).trans w) ((keep 11 (by decide) (by decide)).trans f) mr
  try dsimp only at hC C
  rw [keep 13 (by decide) (by decide)] at C
  have total := Nat.add_le_add hA (Nat.add_le_add hB hC)
  exact ⟨ta+(tb+tc),by simpa only [liveEnterCost,Nat.add_assoc] using total,
    Block.seq_run A' (Block.seq_run B' (keepClockInputs r C))⟩

#print axioms liveEnterTick_runs
end WidthPaper.ReductionComplete.Normalize
