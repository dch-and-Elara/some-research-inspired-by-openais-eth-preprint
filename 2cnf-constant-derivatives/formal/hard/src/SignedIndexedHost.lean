import SignedIndexedEdge
import SignedOldWindowAfter

set_option autoImplicit false

namespace WidthPaper.ReductionComplete.Normalize

open FinalHard.Blocks StackWire ReadTwo SignedLift

open private WidthPaper.ReductionComplete.Normalize.numericVector_eq from SignedHostAfter

abbrev indexedHostWork (d : Nat) := d+4+18+46

def indexedHostResult (d : Nat) : Bank (indexedHostWork d) := pairHostBank (d+4+18)

def indexedHostAfter {d : Nat} (edges bags idx : Bank d) : Block (indexedHostWork d) :=
  let a := firstBanks d 2
  let b := firstBanks (d+4) 16
  let c := firstBanks (d+4+18) 44
  let A := pullBackward edges (0 : Bank 2) 1 2
  let B := indexedEdgeAfter (nextBanks d 2 0) (a idx)
  let P := (liftBlock b A).seq B
  (liftBlock c P).seq (pairHostAfter (b (a bags))
    (indexedEdgeRead (d+4) false) (indexedEdgeRead (d+4) true))

def indexedHostCost (bags : List (List Nat)) (w i u v U : Nat) : Nat :=
  (9*w+3)+indexedEdgeCost w U i u v+pairHostCost bags u v U

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2500000 in
/-- Physically resolve the old host of a known nonsentinel deadline. The
endpoints are read from the exact ordered old-edge tape rather than
provided as proof witnesses or precomputed host metadata. -/
theorem indexedHostAfter_runs {d : Nat} (s : Store d) (edges bags idx : Bank d)
    (old : PathInstance) (path : old.ValidPath) (unit : old.UnitFree)
    (i : Fin (oldSorted old path).length) (U : Nat)
    (raw : s edges = (positiveRowsWire (scheduledEdges old path)).reverse)
    (rt : s bags = (bagTable (numericBags old)).reverse) (ri : s idx = marks i.val)
    (cap : old.n ≤ U) :
    let E := oldSorted old path
    let e := E[i]
    let H := hostsFromOldBags (oldEdges old) (oldBagsOf old) (oldBagsOf_cover old path)
      (oldEdges_loopless old unit)
    ∃ t ≤ indexedHostCost (numericBags old) (positiveRowsWire (scheduledEdges old path)).length
        i.val e.1.val e.2.val U,
      ∃ q : Store (indexedHostWork d),
      (indexedHostAfter edges bags idx).Run
        (twoStores s (emptyStore 66)) t q ∧
      q (indexedHostResult d) = marks (H.host i).val ∧
      ∀ j : Bank d, q (firstBanks d 66 j) = s j := by
  dsimp only
  let E := oldSorted old path
  let e := E[i]
  let Es := scheduledEdges old path
  let i' : Fin Es.length := ⟨i.val,by simpa only [Es,scheduledEdges,List.length_map] using i.isLt⟩
  let w := positiveRowsWire Es
  let p := put (emptyStore 2) 0 w
  let q : Store (d+4) := twoStores s p
  let a := firstBanks d 2
  let b := firstBanks (d+4) 16
  let c := firstBanks (d+4+18) 44
  have L := pullBackward_runs edges (0 : Bank 2) 1 2 (by decide) (by decide) s (emptyStore 2) rfl rfl
  rw [raw,List.length_reverse,List.reverse_reverse,show emptyStore 2 0 = [] from rfl,List.append_nil] at L
  have bs : q (nextBanks d 2 0) = w := (twoStores_right ..).trans (put_here ..)
  have ii : q (a idx) = marks i'.val := (twoStores_left ..).trans ri
  obtain ⟨v,hv,r,R,x,y,keep⟩ := indexedEdgeAfter_runs q (nextBanks d 2 0) (a idx) Es i' U bs ii
    (bareEdgeIds_fit E U cap)
  have readB : r (b (a bags)) = (bagTable (numericBags old)).reverse :=
    (keep _).trans ((twoStores_left ..).trans rt)
  let m : EdgeIds := bareEdgeIds e
  have em : Es[i'] = m := by
    change (E.map bareEdgeIds)[i.val]'(by rw [List.length_map]; exact i.isLt) =
      bareEdgeIds E[i.val]
    rw [List.getElem_map]
  rw [em] at x y hv
  let H := hostsFromOldBags (oldEdges old) (oldBagsOf old) (oldBagsOf_cover old path)
    (oldEdges_loopless old unit)
  have ord : hostOrdinal (numericBags old) m = (H.host i).val := by
    unfold hostOrdinal
    change firstCommon ((old.bags.map (List.map Fin.val)).map (fun b => decide (e.1.val ∈ b)))
      ((old.bags.map (List.map Fin.val)).map (fun b => decide (e.2.val ∈ b))) = _
    rw [WidthPaper.ReductionComplete.Normalize.numericVector_eq old e.1,
      WidthPaper.ReductionComplete.Normalize.numericVector_eq old e.2]
    exact exactEarliestHost (oldEdges old) (oldBagsOf old) (oldBagsOf_cover old path)
      (oldEdges_loopless old unit) i
  obtain ⟨f,hf,scr,Q,last⟩ := pairHostFramed_runs r (b (a bags)) (indexedEdgeRead (d+4) false)
    (indexedEdgeRead (d+4) true) (numericBags old) m.1 m.2 U
    (hostOrdinal_bound (numericBags old) m) readB x y (numericBags_fit old U cap)
  change (twoStores r scr) (indexedHostResult d) = marks (hostOrdinal (numericBags old) m) at last
  rw [ord] at last
  have C := lift_first_run (emptyStore 44) (Block.seq_run (lift_first_run (emptyStore 16) L) R)
  have src : @twoStores (d+4+18) 44
      (@twoStores (d+4) 16 (twoStores s (emptyStore 2)) (emptyStore 16)) (emptyStore 44) =
      twoStores s (emptyStore 66) := by
    funext j
    by_cases h : j.val < d+2
    · have a : j.val < d+4+2 := by omega
      have b' : j.val < d+4+18+2 := by omega
      simp [twoStores,h,a,b']
    · by_cases a : j.val < d+4+2 <;> by_cases b' : j.val < d+4+18+2 <;>
        simp [twoStores,h,a,b',emptyStore]
  have combined := Block.seq_run C Q
  rw [src] at combined
  refine ⟨(9*w.length+3)+v+f,?_,@twoStores (d+4+18) 44 r scr,combined,last,?_⟩
  · change (9*w.length+3)+v+f ≤ (9*w.length+3)+indexedEdgeCost w.length U i.val m.1 m.2+
      pairHostCost (numericBags old) m.1 m.2 U
    have hv' : v ≤ indexedEdgeCost w.length U i.val m.1 m.2 := hv
    omega
  · intro j
    change (@twoStores (d+4+18) 44 r scr) (c (b (a j))) = s j
    exact (twoStores_left ..).trans ((keep _).trans (twoStores_left ..))

#print axioms indexedHostAfter_runs

end WidthPaper.ReductionComplete.Normalize

