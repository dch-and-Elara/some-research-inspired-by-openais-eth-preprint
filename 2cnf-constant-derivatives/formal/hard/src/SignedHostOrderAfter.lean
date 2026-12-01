import SignedHostBagCount
import RawSignedPrelude

set_option autoImplicit false

namespace WidthPaper.ReductionComplete.Normalize

open FinalHard.Blocks StackWire ReadTwo SignedLift Emitter

open private WidthPaper.SignedLift.host from HostedInput
open private WidthPaper.ReductionComplete.Normalize.numericVector_eq from SignedHostAfter

def bareEdgeIds {N : Nat} (e : Fin N × Fin N) : EdgeIds := (e.1.val,e.2.val)

def numericBags (old : PathInstance) : List (List Nat) := old.bags.map (List.map Fin.val)

def scheduledEdges (old : PathInstance) (p : old.ValidPath) : List EdgeIds :=
  (ordered (oldEdges old) (oldBagsOf old) (oldBagsOf_cover old p)).map bareEdgeIds

theorem numericBags_fit (old : PathInstance) (U : Nat) (h : old.n ≤ U) :
    ∀ b ∈ numericBags old, ∀ v ∈ b, v ≤ U := by
  intro b hb v hv
  obtain ⟨xs,_,rfl⟩ := List.mem_map.mp hb
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp hv
  exact j.isLt.le.trans h

theorem bareEdgeIds_fit {N : Nat} (E : List (Fin N × Fin N)) (U : Nat) (h : N ≤ U) :
    ∀ e ∈ E.map bareEdgeIds, e.1 ≤ U ∧ e.2 ≤ U := by
  intro e he
  obtain ⟨a,_,rfl⟩ := List.mem_map.mp he
  exact ⟨a.1.isLt.le.trans h,a.2.isLt.le.trans h⟩

theorem bareEdgeIds_loopless {N : Nat} (E : List (Fin N × Fin N))
    (H : ∀ e ∈ E, e.1 ≠ e.2) : ∀ e ∈ E.map bareEdgeIds, e.1 ≠ e.2 := by
  intro e he same
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp he
  exact H a ha (Fin.ext same)

/-- An exact transport along the numerical codec, including tie order. -/
theorem hostBuckets_eq_numbered (old : PathInstance) (p : old.ValidPath) (unit : old.UnitFree) :
    hostBuckets (hostOrdinal (numericBags old)) (numericBags old).length
      ((oldEdges old).map bareEdgeIds) = scheduledEdges old p := by
  let E := oldEdges old
  let T := old.bags.length
  let p' := oldBagsOf_cover old p
  let B := oldBagsOf old
  let key := fun e => (WidthPaper.SignedLift.host E B p' e).val
  let numKey := hostOrdinal (numericBags old)
  have eq (e : Fin old.n × Fin old.n) (he : e ∈ E) : numKey (bareEdgeIds e) = key e := by
    obtain ⟨i,hi⟩ := List.mem_iff_get.mp ((ordered_perm E B p').mem_iff.mpr he)
    rw [←hi]
    dsimp only [numKey,bareEdgeIds,hostOrdinal,numericBags,key]
    rw [WidthPaper.ReductionComplete.Normalize.numericVector_eq old ((ordered E B p').get i).1,
      WidthPaper.ReductionComplete.Normalize.numericVector_eq old ((ordered E B p').get i).2]
    exact exactEarliestHost E B p' (oldEdges_loopless old unit) i
  have transport :
      hostBuckets numKey T (E.map bareEdgeIds) = (hostBuckets key T E).map bareEdgeIds := by
    unfold hostBuckets
    rw [List.map_flatMap]
    apply List.flatMap_congr
    intro j _
    rw [List.filter_map]
    apply congrArg (List.map bareEdgeIds)
    apply List.filter_congr
    intro e he
    simp only [Function.comp_apply,eq e he]
  change hostBuckets numKey (numericBags old).length (E.map bareEdgeIds) = _
  rw [show (numericBags old).length = T from List.length_map _,transport]
  rw [show hostBuckets key T E = ordered E B p' from hostBuckets_eq_ordered E B p']
  rfl

def hostVisitEnvelope (U : Nat) : Nat :=
  let v := (9*U+44)*U+23*U+6
  187*(2*v+41*U+46)+35*U+120

def hostStageBudget (U : Nat) : Nat :=
  let V := hostVisitEnvelope U
  (9*U+44)*U+35*U+11+((6*U+(V+1)*U+6)*U+1)

theorem hostStageBudget_poly {f : Nat → Nat} (hf : StepPolynomial f) :
    StepPolynomial (fun L => hostStageBudget (f L)) := by
  let c := StepPolynomial.constant
  let v := (((((c 9).mul hf).add (c 44)).mul hf).add ((c 23).mul hf)).add (c 6)
  let k := ((((c 2).mul v).add ((c 41).mul hf)).add (c 46))
  let w := ((((c 187).mul k).add ((c 35).mul hf)).add (c 120))
  let p := ((((c 6).mul hf).add ((w.add (c 1)).mul hf)).add (c 6)).mul hf
  let a := (((((c 9).mul hf).add (c 44)).mul hf).add ((c 35).mul hf)).add (c 11)
  exact a.add (p.add (c 1))

def hostStageWork (d : Nat) : Nat := d+16+74

def hostFrameBank (d : Nat) (j : Bank 72) : Bank (hostStageWork d) := nextBanks (d+16) 72 j
def hostOutput (d : Nat) : Bank (hostStageWork d) := hostFrameBank d (bucketMain 8)
def hostOuter (d : Nat) (j : Bank d) : Bank (hostStageWork d) :=
  firstBanks (d+16) 72 (firstBanks d 14 j)

def hostOrderAfter {d : Nat} (edges table : Bank d) : Block (hostStageWork d) :=
  let f := firstBanks d 14
  let init := liftBlock (firstBanks (d+16) 72) (countBagsAfter table)
  let load := pullPlan (bucketMain 9)
    [⟨f edges,bucketMain 1,by decide⟩,⟨f table,bucketMain 6,by decide⟩,
      ⟨bagCountIndex d,bucketMain 13,by decide⟩]
  init.seq (load.seq (liftBlock (nextBanks (d+16) 72) stableHostOrder))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2400000 in
/-- Composable host-order stage. It accepts the emitted edge and bag tapes,
computes the real loop fuel by scanning the actual bags, and retains all
incoming banks for the rest of the signed writer. -/
theorem hostOrderAfter_runs {d : Nat} (s : Store d) (edges table : Bank d)
    (old : PathInstance) (p : old.ValidPath) (unit : old.UnitFree) (U : Nat)
    (re : s edges = positiveRowsWire ((oldEdges old).map bareEdgeIds))
    (rt : s table = (bagTable (numericBags old)).reverse)
    (cap : (s edges).length ≤ U ∧ (s table).length ≤ U ∧ old.n ≤ U) :
    ∃ t ≤ hostStageBudget U, ∃ q : Store (hostStageWork d),
      (hostOrderAfter edges table).Run
        (@twoStores (d+16) 72 (twoStores s (emptyStore 14)) (emptyStore 72)) t q ∧
      q (hostOutput d) = (positiveRowsWire (scheduledEdges old p)).reverse ∧
      ∀ j : Bank d, q (hostOuter d j) = s j := by
  let es := (oldEdges old).map bareEdgeIds
  let w := positiveRowsWire es
  let bags := numericBags old
  let bs := bagTable bags
  let n := bags.length
  let occ := (bags.map List.length).sum
  have W : w.length ≤ U := by simpa only [re] using cap.1
  have V : bs.length ≤ U := by simpa only [rt,List.length_reverse] using cap.2.1
  have N : n ≤ U := (bagTable_lower bags).1.trans V
  have O : occ ≤ U := (bagTable_lower bags).2.trans V
  have E : es.length ≤ U := (edgeTape_lower es).trans W
  have fit := numericBags_fit old U cap.2.2
  obtain ⟨a,ha,A⟩ := countBagsAfter_runs s table bags U rt fit
  let k := countingBagStore [] n (bags.any (fun b => decide (0 ∈ b)))
  let q : Store (d+16) := twoStores s k
  let f := firstBanks d 14
  let routeList : List (BankPull (d+16) 72 (bucketMain 9)) :=
    [⟨f edges,bucketMain 1,by decide⟩,⟨f table,bucketMain 6,by decide⟩,
      ⟨bagCountIndex d,bucketMain 13,by decide⟩]
  have readE : q (f edges) = w := (twoStores_left ..).trans re
  have readT : q (f table) = bs.reverse := (twoStores_left ..).trans rt
  have readC : q (bagCountIndex d) = marks n := bagCountIndex_read s [] n _
  have B := pullPlan_runs (bucketMain 9) routeList q (emptyStore 72) rfl
  have loaded : pulledStore routeList q (emptyStore 72) = bucketFrame [] w bs.reverse 0 n [] := by
    unfold routeList pulledStore
    simp only [List.foldl_cons,List.foldl_nil,readE,readT,readC]
    change _ = twoStores (bucketRegs [] w bs.reverse 0 n []) (emptyStore 58)
    rw [show emptyStore 72 = twoStores (emptyStore 12) (emptyStore 58) from (@twoStores_empty 12 58).symm]
    simp only [twoStores_left,twoStores_put_first,List.append_nil,emptyStore]
    rw [show put (emptyStore 12) 1 w 6 = [] from rfl,List.append_nil,
      show put (put (emptyStore 12) 1 w) 6 bs.reverse 13 = [] from rfl,List.append_nil]
    congr 1
    funext i
    fin_cases i <;> rfl
  rw [loaded] at B
  have time : pullPlanTime routeList q ≤ 18*U+7 := by
    change (6*(q (f edges)).length+2+(6*(q (f table)).length+2+
      (6*(q (bagCountIndex d)).length+2+0)))+1 ≤ _
    rw [readE,readT,readC,List.length_reverse,marks_len]
    omega
  obtain ⟨b,hb,C⟩ := stableHostOrder_runs es bags 0 n U [] (by omega)
    (bareEdgeIds_fit (oldEdges old) U cap.2.2) fit
  rw [bucketSuffix_zero,hostBuckets_eq_numbered old p unit,List.append_nil,Nat.zero_add] at C
  let m := bucketFrame [] w bs.reverse n 0 (positiveRowsWire (scheduledEdges old p)).reverse
  have vc : vectorCost bags U U ≤ (9*U+44)*U+23*U+6 := by
    change 9*bs.length+3+(6*U+2)+(9*U+44)*occ+8*n+1 ≤ _
    have mul := Nat.mul_le_mul_left (9*U+44) O
    omega
  have hv : hostVisit bags U ≤ hostVisitEnvelope U := by
    dsimp only [hostVisit,hostVisitEnvelope,pairHostCost]
    change bags.length ≤ U at N
    omega
  have hb' := (Nat.add_le_add_right (Nat.mul_le_mul
    (Nat.add_le_add_right (Nat.add_le_add (Nat.mul_le_mul_left 6 W)
      (Nat.mul_le_mul (Nat.add_le_add_right hv 1) E)) 6) N) 1)
  have hc : b ≤ (6*U+(hostVisitEnvelope U+1)*U+6)*U+1 := hb.trans hb'
  have ha' : a ≤ (9*U+44)*U+17*U+4 := by
    have m := Nat.mul_le_mul_left (9*U+44) O
    change a ≤ 9*bs.length+3+(9*U+44)*occ+8*n+1 at ha
    omega
  have P := Block.seq_run (lift_first_run (emptyStore 72) A)
    (Block.seq_run B (lift_next_run q C))
  refine ⟨a+(pullPlanTime routeList q+b),by dsimp only [hostStageBudget]; omega,
    @twoStores (d+16) 72 q m,P,?_,?_⟩
  · exact (twoStores_right ..).trans ((twoStores_left ..).trans rfl)
  · intro j
    exact (twoStores_left ..).trans (twoStores_left ..)

#print axioms hostBuckets_eq_numbered
#print axioms hostOrderAfter_runs

end WidthPaper.ReductionComplete.Normalize

