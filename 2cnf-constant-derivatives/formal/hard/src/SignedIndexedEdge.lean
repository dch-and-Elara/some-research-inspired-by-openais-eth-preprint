import SignedRankAfter
import SignedHostMachine
import SignedLiveDegree

set_option autoImplicit false

namespace WidthPaper.ReductionComplete.Normalize

open FinalHard.Blocks StackWire ReadTwo

open private WidthPaper.ReductionComplete.Normalize.rowLengthBound
  WidthPaper.ReductionComplete.Normalize.rowValueBound from SignedLiveDegree

private def indexedEdgeLoad {d : Nat} (edgeTape position : Bank d) : Block (d+18) :=
  pullPlan (9 : Bank 16) [⟨edgeTape,0,by decide⟩,⟨position,16,by decide⟩]

private def parseIndexedEdge : Block 16 :=
  liftBlock (firstBanks 14 0) (liftBlock (firstBanks 12 0) readPositivePair)

def indexedEdgeAfter {d : Nat} (edgeTape position : Bank d) : Block (d+18) :=
  (indexedEdgeLoad edgeTape position).seq
    (liftBlock (nextBanks d 16) (countDegreePrefix.seq parseIndexedEdge))

def indexedEdgeRead (d : Nat) (right : Bool) : Bank (d+18) :=
  nextBanks d 16 (firstBanks 14 0 (firstBanks 12 0 (if right then 4 else 3)))

def indexedEdgeCost (W M i u v : Nat) : Nat :=
  6*(W+i)+5+(36*M+170)*i+1+2*(u+v)+12

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1700000 in
/-- Fetch the edge at an actual ordinal position by scanning real records.
This allows the deadline from the matching stream to recover the host from
the retained original edge and bag streams, without a supplied index table. -/
theorem indexedEdgeAfter_runs {d : Nat} (orig : Store d) (table position : Bank d)
    (E : List EdgeIds) (i : Fin E.length) (U : Nat)
    (raw : orig table = positiveRowsWire E) (idx : orig position = marks i.val)
    (fit : ∀ e ∈ E, e.1 ≤ U ∧ e.2 ≤ U) :
    let e := E[i]
    ∃ t ≤ indexedEdgeCost (positiveRowsWire E).length U i.val e.1 e.2,
      ∃ q : Store (d+18),
      (indexedEdgeAfter table position).Run (twoStores orig (emptyStore 16)) t q ∧
      q (indexedEdgeRead d false) = marks e.1 ∧ q (indexedEdgeRead d true) = marks e.2 ∧
      ∀ j : Bank d, q (firstBanks d 16 j) = orig j := by
  dsimp only
  let w := positiveRowsWire E
  let e := E[i]
  let remaining := positiveRowsWire (E.drop (i.val+1))
  let F := positiveRows E
  let a := ((F.take i.val).filter (rowHits 0)).length
  let I : List (BankPull d 16 9) := [⟨table,0,by decide⟩,⟨position,16,by decide⟩]
  have load := pullPlan_runs (9 : Bank 16) I orig (emptyStore 16) rfl
  change (indexedEdgeLoad table position).Run (twoStores orig (emptyStore 16))
    ((6*(orig table).length+2+(6*(orig position).length+2+0))+1)
    (twoStores orig (put (put (emptyStore 16) 0 (orig table++[])) 16 (orig position++[]))) at load
  have form : put (put (emptyStore 16) 0 w) 16 (marks i.val) = prefixDegreeStore w 0 0 i.val := by
    funext j; fin_cases j <;> rfl
  rw [raw,idx,marks_len,List.append_nil,List.append_nil,form,
    show 6*w.length+2+(6*i.val+2+0)+1 = 6*(w.length+i.val)+5 by omega] at load
  obtain ⟨u,hu,A⟩ := countDegreePrefix_runs F 0 U 0 i.val
    (WidthPaper.ReductionComplete.Normalize.rowLengthBound E)
    (WidthPaper.ReductionComplete.Normalize.rowValueBound E U fit) (Nat.zero_le U)
  have h : i.val ≤ F.length := by simpa only [F,positiveRows,List.length_map] using i.isLt.le
  have tailF : numericCNFWire (F.drop i.val) = numericRowWire (positiveRow e.1 e.2)++remaining := by
    rw [show F.drop i.val = positiveRows (E.drop i.val) from List.map_drop.symm]
    rw [List.drop_eq_getElem_cons i.isLt]
    rfl
  rw [Nat.zero_add,Nat.sub_eq_zero_of_le h,tailF] at A
  rw [Nat.min_eq_left h] at hu
  let s := hitStore (numericRowWire (positiveRow e.1 e.2)++remaining) 0 false
  let z := put (put (put s 0 remaining) 3 (marks e.1)) 4 (marks e.2)
  have B := readPositivePair_runs s e remaining rfl rfl rfl
  let r : Store 0 := fun j => if j=0 then marks a else []
  let k : Store 0 := emptyStore 0
  have Y := lift_first_run k (lift_first_run r B)
  let q : Store 16 := twoStores (twoStores z r) k
  have ready : twoStores (twoStores s r) k =
      prefixDegreeStore (numericRowWire (positiveRow e.1 e.2)++remaining) 0 a 0 := by
    have K : ∀ (j : Bank 0), (if j=0 then marks 0 else []) = ([] : Word) := by
      intro j; fin_cases j <;> rfl
    congr 1
    funext j
    exact (K j).symm
  rw [ready] at Y
  have step := Block.seq_run load (lift_next_run orig (Block.seq_run A Y))
  refine ⟨6*(w.length+i.val)+5+(u+(2*(e.1+e.2)+12)),by unfold indexedEdgeCost; dsimp only [w,e]; omega,
    twoStores orig q,step,?_,?_,?_⟩
  · exact (twoStores_right ..).trans ((twoStores_left ..).trans ((twoStores_left ..).trans rfl))
  · exact (twoStores_right ..).trans ((twoStores_left ..).trans ((twoStores_left ..).trans rfl))
  · intro j
    exact twoStores_left ..

#print axioms indexedEdgeAfter_runs

end WidthPaper.ReductionComplete.Normalize

