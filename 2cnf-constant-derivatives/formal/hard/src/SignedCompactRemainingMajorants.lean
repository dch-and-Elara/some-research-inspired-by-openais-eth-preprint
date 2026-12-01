import SignedCompactEnterMajorant
import SignedEdgeTapeLoop
import SignedGroupOnce
import SignedCompactInit
import SignedIntervalEmit

set_option autoImplicit false

namespace WidthPaper.ReductionComplete.Normalize.CompactMaj
open FinalHard.Blocks StackWire ReadTwo SignedLift

def exitPull (u : Nat) := 8*(6*(u+2)+2)+1
def closing (u : Nat) := callBound 86 (exitPull u+(window u+6*u+4+tick u))
def edge (u : Nat) := callBound 86 (exitPull u+(idx u+6*u+4+tick u))
def dimensions (u : Nat) :=
  deadlineAfterBudget u u 0 0 u + callBound 14 (9*u+3+(9*u+44)*u+8*u+1)+
    (6*u+2+5+6*u+2+3+6*u+2+6*u+2)+tickAfterBudget (scale u) (scale u) (scale u) (scale u) (scale u)

open private WidthPaper.ReductionComplete.Normalize.exitPlan from SignedExitCarry in
private theorem exit_plan_le (s : Store 30) (old : PathInstance) (p : old.ValidPath) {L S u : Nat}
    (b : Inputs old p L S u) (src : CompactInputs s old p L S)
    (v : (s 11).length ≤ u) (i : (s 28).length ≤ u) :
    pullPlanTime (WidthPaper.ReductionComplete.Normalize.exitPlan (compactClock 13) 28 4) s ≤ exitPull u := by
  have bi := b.bags
  have ed := b.edges
  have all := b.all
  have ne := b.nEdges
  simp only [exitPull,pullPlanTime,WidthPaper.ReductionComplete.Normalize.exitPlan,compactClock,List.map_cons,List.map_nil,List.sum_cons,
    List.sum_nil,src.bags,src.edges,src.count,src.place,src.micro,src.all,List.length_reverse,marks_len]
  omega

theorem closing_le (s : Store 30) (old : PathInstance) (p : old.ValidPath) {L S u a : Nat}
    (b : Inputs old p L S u) (src : CompactInputs s old p L S)
    (v : (s 11).length ≤ u) (i : (s 28).length ≤ u) (ha : a ≤ u) :
    groupClosingCost s old p L a ≤ closing u := by
  have pull := exit_plan_le s old p b src v i
  have w := window_le b.bags ha b.dims
  have m := b.nEdges
  have tt := b.nBags
  have n := b.all
  have scl : old.bags.length+((oldSorted old p).length+2)+(old.n*(L+1)+1) ≤ scale u := by unfold scale; omega
  have t := tick_le scl scl scl scl scl
  unfold groupClosingCost closing callBound tick
  dsimp only
  gcongr

theorem edge_le (s : Store 30) (old : PathInstance) (p : old.ValidPath) {L S u a : Nat}
    (b : Inputs old p L S u) (src : CompactInputs s old p L S)
    (v : (s 11).length ≤ u) (i : (s 28).length ≤ u) (ha : a ≤ u) :
    oldEdgeTickCap s old p L a ≤ edge u := by
  have pull := exit_plan_le s old p b src v i
  have host := idx_le b.bags b.edges b.nEdges b.dims b.dims b.dims
  have m := b.nEdges
  have tt := b.nBags
  have n := b.all
  have scl : old.bags.length+((oldSorted old p).length+2)+(old.n*(L+1)+1) ≤ scale u := by unfold scale; omega
  have t := tick_le scl scl scl scl scl
  unfold oldEdgeTickCap edge callBound tick
  dsimp only
  gcongr

open private WidthPaper.ReductionComplete.Normalize.countCarryCost from SignedCompactInit in
theorem dimensions_le (bs : List (List Nat)) {E M NB T N B u : Nat}
    (tape : (bagTable bs).length ≤ u) (he : E≤u) (hm : M≤u) (hnb : NB≤u)
    (ht : T≤u) (hn : N≤u) (hb : B≤u) :
    compactDimensionsCost bs E M NB T N B ≤ dimensions u := by
  have hcnt := (bagTable_lower bs).1.trans tape
  have hs := (bagTable_lower bs).2.trans tape
  have big : u+2 ≤ scale u := by unfold scale; omega
  have tick' := tick_le (ht.trans (by omega : u≤scale u)) (by omega : M+2≤scale u)
    (Nat.zero_le _) (by omega : NB+1≤scale u) (Nat.zero_le _)
  have dl : deadlineAfterBudget E M 0 0 B ≤ deadlineAfterBudget u u 0 0 u := by
    unfold deadlineAfterBudget deadlineStepBudget lessBudget; gcongr
  unfold compactDimensionsCost dimensions WidthPaper.ReductionComplete.Normalize.countCarryCost callBound
  gcongr

def span (u : Nat) := u*(u+2)*(u+1)
def row (u : Nat) := intervalBoundCost (enter u) u u (span u)+
  (writeTapeIntervalCost u (span u) (span u)+writeTapeOrdinalCost (span u)+
    writeTapeOrdinalCost (span u)+5+((3*span u+1)*2+1))

theorem row_le (old : PathInstance) (p : old.ValidPath) {L S u : Nat}
    (b : Inputs old p L S u) (j c : Nat) (hj : j ≤ u)
    (hc : c ≤ old.bags.length*((oldSorted old p).length+2)*(old.n*(L+1)+1))
    (r : NumericInterval) (ri : r.id≤old.n*(L+1))
    (re : r.enterAt≤old.bags.length*((oldSorted old p).length+2)*(old.n*(L+1)+1))
    (rs : r.stopAt≤old.bags.length*((oldSorted old p).length+2)*(old.n*(L+1)+1)) :
    intervalBoundCost (enter u) j (L+1) c+
      intervalBytesCost r (old.bags.length*((oldSorted old p).length+2)*(old.n*(L+1)+1)) ≤ row u := by
  have m := b.nEdges
  have t := b.nBags
  have nn := b.all
  have cp := b.copies
  have span' : old.bags.length*((oldSorted old p).length+2)*(old.n*(L+1)+1) ≤ span u := by
    unfold span; gcongr
  have id := ri.trans nn
  have en := re.trans span'
  have st := rs.trans span'
  have cl := hc.trans span'
  unfold row intervalBoundCost intervalBytesCost writeTapeIntervalCost writeTapeOrdinalCost callBound lessBudget
  gcongr

set_option maxHeartbeats 1200000 in
theorem closing_poly : StepPolynomial closing := by
  refine ⟨3999822423,3,fun n => ?_⟩
  refine Nat.le.intro (k := 3170967748 +10285686575 *n+10818116481 *n^2+3723986157 *n^3) ?_
  unfold closing exitPull window vec tick callBound scale tickAfterBudget tickCost appendProductCost
  ring

set_option maxHeartbeats 1200000 in
theorem edge_poly : StepPolynomial edge := by
  refine ⟨4022657696,3,fun n => ?_⟩
  refine Nat.le.intro (k := 3191702771 +10336002061 *n+10884077610 *n^2+3746821430 *n^3) ?_
  unfold edge exitPull idx indexedEdgeCost vec tick callBound scale tickAfterBudget tickCost appendProductCost
  ring

set_option maxHeartbeats 1200000 in
theorem dimensions_poly : StepPolynomial dimensions := by
  refine ⟨15369850,3,fun n => ?_⟩
  refine Nat.le.intro (k := 12311361 +39459716 *n+41465869 *n^2+14352004 *n^3) ?_
  unfold dimensions callBound deadlineAfterBudget deadlineStepBudget lessBudget scale tickAfterBudget tickCost appendProductCost
  ring

set_option maxHeartbeats 1200000 in
theorem row_poly : StepPolynomial row := by
  refine ⟨8390282492,3,fun n => ?_⟩
  refine Nat.le.intro (k := 6726652648 +21520891616 *n+22645825976 *n^2+7838607204 *n^3) ?_
  unfold row intervalBoundCost writeTapeIntervalCost writeTapeOrdinalCost enter callBound live copyBoundsBudget deadlineAfterBudget deadlineStepBudget select window idx vec
    indexedEdgeCost lessBudget tick scale tickAfterBudget tickCost appendProductCost span
  ring

#print axioms closing_le
#print axioms edge_le
#print axioms dimensions_le
#print axioms row_le
#print axioms row_poly
end WidthPaper.ReductionComplete.Normalize.CompactMaj