import SignedCompactSlots
import SignedHostBagCount

set_option autoImplicit false

namespace WidthPaper.ReductionComplete.Normalize.CompactMaj
open FinalHard.Blocks StackWire ReadTwo SignedLift

/-- A single ceiling on actual input field sizes. The event/interval tables being accumulated
are **not** included; scanning a copy never pulls them back into its temporary slot. -/
structure Inputs (old : PathInstance) (p : old.ValidPath) (L S U : Nat) : Prop where
  bags : (bagTable (numericBags old)).length ≤ U
  edges : (positiveRowsWire (scheduledEdges old p)).length ≤ U
  matching : (numericCNFWire (matchingRows ((oldSorted old p).map bareEdgeIds) (L+1) S)).length ≤ U
  copies : L+1 ≤ U
  all : old.n*(L+1) ≤ U
  dims : old.n ≤ U

theorem Inputs.nBags {old : PathInstance} {p : old.ValidPath} {L S U : Nat}
    (h : Inputs old p L S U) : old.bags.length ≤ U := by
  have hi := (bagTable_lower (numericBags old)).1.trans h.bags
  simpa only [numericBags,List.length_map] using hi

theorem Inputs.nEdges {old : PathInstance} {p : old.ValidPath} {L S U : Nat}
    (h : Inputs old p L S U) : (oldSorted old p).length ≤ U := by
  have hi := (edgeTape_lower (scheduledEdges old p)).trans h.edges
  simpa only [scheduledEdges,oldSorted,List.length_map] using hi

def vec (u : Nat) := 9*u+3+(6*u+2)+(9*u+44)*u+8*u+1
def window (u : Nat) := 97*(vec u+9*u+3+(15*u+15)*u+1)+33
def idx (u : Nat) := 217*((9*u+3)+indexedEdgeCost u u u u u+(vec u+vec u+21*u+7))+73
def select (u : Nat) := window u+idx u+lessBudget u u+6*(u+u)+12
def scale (u : Nat) := u+(u+2)+(u+1)
def tick (u : Nat) := tickAfterBudget (scale u) (scale u) (scale u) (scale u) (scale u)
def live (u : Nat) := copyBoundsBudget u u u+deadlineAfterBudget u u (u*u+u) ((u+1)*u) u+
  (select u+tick u)
def enter (u : Nat) := callBound 86 ((9*(6*(u+2)+2)+1)+live u)

theorem vector_le {bs : List (List Nat)} {u v n : Nat} (bag : (bagTable bs).length ≤ u)
    (a : v ≤ u) (b : n ≤ u) : vectorCost bs v n ≤ vec u := by
  have count := (bagTable_lower bs).1.trans bag
  have sum := (bagTable_lower bs).2.trans bag
  unfold vectorCost vec
  gcongr

theorem window_le {bs : List (List Nat)} {u v n : Nat} (bag : (bagTable bs).length ≤ u)
    (hv : v ≤ u) (hn : n ≤ u) : oldWindowCarryCost bs v n ≤ window u := by
  have count := (bagTable_lower bs).1.trans bag
  have vBound := vector_le bag hv hn
  unfold oldWindowCarryCost oldWindowCost window
  gcongr

theorem idx_le {bs : List (List Nat)} {u w i a b n : Nat} (bag : (bagTable bs).length ≤ u)
    (hw : w ≤ u) (hi : i ≤ u) (ha : a ≤ u) (hb : b ≤ u) (hn : n ≤ u) :
    indexedHostCarryCost bs w i a b n ≤ idx u := by
  have edge : indexedEdgeCost w n i a b ≤ indexedEdgeCost u u u u u := by
    unfold indexedEdgeCost; gcongr
  have vA := vector_le bag ha hn
  have vB := vector_le bag hb hn
  have count := (bagTable_lower bs).1.trans bag
  unfold indexedHostCarryCost indexedHostCost pairHostCost idx
  gcongr

theorem tick_le {h w o f m u : Nat} (a : h ≤ u) (b : w ≤ u) (c : o ≤ u) (d : f ≤ u) (e : m ≤ u) :
    tickAfterBudget h w o f m ≤ tickAfterBudget u u u u u := by
  unfold tickAfterBudget tickCost appendProductCost
  gcongr

theorem live_le {bs : List (List Nat)} {E M N B v j D K T u : Nat}
    (bag : (bagTable bs).length ≤ u) (he : E ≤ u) (hm : M ≤ u) (hn : N ≤ u) (hb : B ≤ u)
    (hv : v ≤ u) (hj : j ≤ u) (hd : D ≤ u) (hk : K ≤ u) (ht : T ≤ u)
    (many : N*B ≤ u) :
    liveEnterCost bs E M N B v j D K T ≤ live u := by
  have scaled : T+(K+2)+(N*B+1)≤scale u := by unfold scale; omega
  have t := tick_le scaled scaled scaled scaled scaled
  have window' := window_le bag hv hn
  have host := idx_le bag he hk hn hn hn
  have sl : selectClockBudget bs E N v D K ≤ select u := by
    unfold selectClockBudget select lessBudget; gcongr
  have cp : copyBoundsBudget v B j ≤ copyBoundsBudget u u u := by
    unfold copyBoundsBudget appendProductCost; gcongr
  have dl : deadlineAfterBudget M K (v*B+j) ((v+1)*B) (N*B) ≤
      deadlineAfterBudget u u (u*u+u) ((u+1)*u) u := by
    unfold deadlineAfterBudget deadlineStepBudget lessBudget; gcongr
  exact Nat.add_le_add (Nat.add_le_add cp dl) (Nat.add_le_add sl t)

set_option maxRecDepth 4096 in
theorem enter_le (s : Store 30) (slot : Bank 30) (old : PathInstance) (path : old.ValidPath)
    {L S D u : Nat} (v : Fin old.n) (j : Fin (L+1)) (bound : Inputs old path L S u)
    (src : CompactInputs s old path L S) (rv : s 11=marks v.val) (rj : s slot=marks j.val)
    (hd : D ≤ (oldSorted old path).length) :
    compactEnterBudget s slot old path (L+1) v.val j.val D ≤ enter u := by
  have b := bound.bags
  have e := bound.edges
  have m := bound.nEdges
  have nb := bound.all
  have nn := bound.dims
  have copies := bound.copies
  have matchBound := bound.matching
  have vBound := v.isLt.le.trans nn
  have jBound := j.isLt.le.trans copies
  have tape : (s 2).length ≤ u := by rw [src.matching,List.length_reverse]; exact matchBound
  have pl : pullPlanTime (enterPlan (compactClock slot)) s ≤ 9*(6*(u+2)+2)+1 := by
    simp only [pullPlanTime,enterPlan,compactClock,List.map_cons,List.map_nil,List.sum_cons,
      List.sum_nil,src.bags,src.edges,src.count,src.size,src.micro,src.place,rv,rj,
      List.length_reverse,marks_len]
    omega
  have live' := live_le b e tape nn copies vBound jBound (hd.trans m) m bound.nBags nb
  unfold compactEnterBudget enter callBound
  gcongr

set_option maxHeartbeats 1200000 in
theorem enter_poly : StepPolynomial enter := by
  refine ⟨4195130497,3,fun n => ?_⟩
  refine Nat.le.intro (k := 3363317315 +10760417058 *n+11322884875 *n^2+3919294231 *n^3) ?_
  unfold enter callBound live copyBoundsBudget deadlineAfterBudget deadlineStepBudget select window idx vec
    indexedEdgeCost lessBudget tick scale tickAfterBudget tickCost appendProductCost
  ring

#print axioms enter_le
#print axioms enter_poly
end WidthPaper.ReductionComplete.Normalize.CompactMaj