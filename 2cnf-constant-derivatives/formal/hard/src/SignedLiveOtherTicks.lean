import SignedClockActualTick

set_option autoImplicit false

namespace WidthPaper.ReductionComplete.Normalize

open FinalHard.Blocks StackWire ReadTwo SignedLift

open private WidthPaper.ReductionComplete.Normalize.computeActualTick
  WidthPaper.ReductionComplete.Normalize.computeActualTick_runs from SignedClockActualTick
open private WidthPaper.ReductionComplete.Normalize.windowBranch_runs
  WidthPaper.ReductionComplete.Normalize.pushOffset_runs
  WidthPaper.ReductionComplete.Normalize.exitBranch
  WidthPaper.ReductionComplete.Normalize.middleBranch from SignedClockSite

def liveClosingTick : Block 82 :=
  WidthPaper.ReductionComplete.Normalize.exitBranch.seq WidthPaper.ReductionComplete.Normalize.computeActualTick

def liveOldEdgeTick : Block 82 :=
  WidthPaper.ReductionComplete.Normalize.middleBranch.seq WidthPaper.ReductionComplete.Normalize.computeActualTick

private def withSite (s : Store 12) (host offset : Nat) : Store 12 :=
  put (put s 6 (marks host)) 7 (marks offset)

private theorem withSite_before (s : Store 12) (host offset : Nat) (i : Bank 12)
    (u : i ≠ 6) (v : i ≠ 7) : withSite s host offset i = s i :=
  (put_other _ v _).trans (put_other _ u _)

private theorem tickWithSite_runs (s : Store 12) (host offset M NB T : Nat)
    (vw : s 10 = marks (M+2)) (vf : s 11 = marks (NB+1)) (vm : s 12 = marks NB)
    (h : host ≤ T) (o : offset ≤ M+1) :
    let U := T+(M+2)+(NB+1)
    let tick := tickValue host (M+2) offset (NB+1) NB
    ∃ t ≤ tickAfterBudget U U U U U,
      WidthPaper.ReductionComplete.Normalize.computeActualTick.Run
        (twoStores (withSite s host offset) (emptyStore 68)) t
        (twoStores (put (withSite s host offset) 13 (marks tick++s 13)) (emptyStore 68)) := by
  dsimp only
  let U := T+(M+2)+(NB+1)
  let p := withSite s host offset
  have rh : p 6 = marks host := (put_other _ (by decide) _).trans (put_here ..)
  have ro : p 7 = marks offset := put_here ..
  obtain ⟨t,ht,R⟩ := WidthPaper.ReductionComplete.Normalize.computeActualTick_runs p
    host (M+2) offset (NB+1) NB rh
    ((withSite_before s host offset 10 (by decide) (by decide)).trans vw) ro
    ((withSite_before s host offset 11 (by decide) (by decide)).trans vf)
    ((withSite_before s host offset 12 (by decide) (by decide)).trans vm)
  have prev : p 13 = s 13 := withSite_before s host offset 13 (by decide) (by decide)
  rw [prev] at R
  have bound := tickAfterBudget_bounded host (M+2) offset (NB+1) NB U
    (by dsimp only [U]; omega) (by dsimp only [U]; omega) (by dsimp only [U]; omega)
    (by dsimp only [U]; omega) (by dsimp only [U]; omega)
  exact ⟨t,ht.trans bound,R⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2200000 in
/-- Closing-event clock. Obtains the last old bag of the live vertex
from actual bag bytes, then emits the exact frozen group closing tick. -/
theorem liveClosingTick_runs (s : Store 12) (old : PathInstance) (path : old.ValidPath)
    (unit : old.UnitFree) (v : Fin old.n) (L : Nat)
    (bags : s 0 = (bagTable (numericBags old)).reverse) (vertex : s 3 = marks v.val)
    (count : s 4 = marks (oldSorted old path).length)
    (h6 : s 6 = []) (h7 : s 7 = []) (h9 : s 9 = [])
    (w : s 10 = marks ((oldSorted old path).length+2))
    (f : s 11 = marks (old.n*(L+1)+1)) (m : s 12 = marks (old.n*(L+1))) :
    let E := oldSorted old path
    let H := hostsFromOldBags (oldEdges old) (oldBagsOf old) (oldBagsOf_cover old path)
      (oldEdges_loopless old unit)
    let U := old.bags.length+(E.length+2)+(old.n*(L+1)+1)
    ∃ t ≤ oldWindowCarryCost (numericBags old) v.val old.n+6*E.length+4+tickAfterBudget U U U U U,
      liveClosingTick.Run (twoStores s (emptyStore 68)) t
        (twoStores (put (withSite s (H.last v).val (E.length+1)) 13
          (marks (closeTick (L:=L) H v).val++s 13)) (emptyStore 68)) := by
  dsimp only
  let E := oldSorted old path
  let H := hostsFromOldBags (oldEdges old) (oldBagsOf old) (oldBagsOf_cover old path)
    (oldEdges_loopless old unit)
  let host := (H.last v).val
  let p := put s 6 (marks host)
  obtain ⟨u,hu,A⟩ := WidthPaper.ReductionComplete.Normalize.windowBranch_runs s old path unit v true
    bags vertex h6
  have B := WidthPaper.ReductionComplete.Normalize.pushOffset_runs p 4 E.length
    ((put_other _ (by decide) _).trans count) ((put_other _ (by decide) _).trans h7)
    ((put_other _ (by decide) _).trans h9) (by decide) (by decide)
  obtain ⟨t,ht,C⟩ := tickWithSite_runs s host (E.length+1) E.length (old.n*(L+1))
    old.bags.length w f m (H.last v).isLt.le le_rfl
  try dsimp only at C ht
  have e := closeTick_as_scalar (L:=L) H v
  change (closeTick (L:=L) H v).val = tickValue host (E.length+2) (E.length+1)
    (old.n*(L+1)+1) (old.n*(L+1)) at e
  rw [← e] at C
  exact ⟨u+(6*E.length+4)+t,
    by simpa only [Nat.add_assoc] using Nat.add_le_add (Nat.add_le_add_right hu (6*E.length+4)) ht,
    Block.seq_run (Block.seq_run A B) C⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2200000 in
/-- Edge-event clock. Reads the endpoints of the actual original edge
at the live index, finds its earliest host and emits its exact timed event. -/
theorem liveOldEdgeTick_runs (s : Store 12) (old : PathInstance) (path : old.ValidPath)
    (unit : old.UnitFree) (L S Δ : Nat) (i : Fin (oldSorted old path).length)
    (bags : s 0 = (bagTable (numericBags old)).reverse)
    (edges : s 1 = (positiveRowsWire (scheduledEdges old path)).reverse) (idx : s 5 = marks i.val)
    (h6 : s 6 = []) (h7 : s 7 = []) (h9 : s 9 = [])
    (w : s 10 = marks ((oldSorted old path).length+2))
    (f : s 11 = marks (old.n*(L+1)+1)) (m : s 12 = marks (old.n*(L+1))) :
    let E := oldSorted old path
    let H := hostsFromOldBags (oldEdges old) (oldBagsOf old) (oldBagsOf_cover old path)
      (oldEdges_loopless old unit)
    let U := old.bags.length+(E.length+2)+(old.n*(L+1)+1)
    ∃ t ≤ indexedHostCarryCost (numericBags old) (positiveRowsWire (scheduledEdges old path)).length
        E.length old.n old.n old.n+6*i.val+4+tickAfterBudget U U U U U,
      liveOldEdgeTick.Run (twoStores s (emptyStore 68)) t
        (twoStores (put (withSite s (H.host i).val (i.val+1)) 13
          (marks (edgeTick (L:=L) (s:=S) (Δ:=Δ) H i).val++s 13)) (emptyStore 68)) := by
  dsimp only
  let E := oldSorted old path
  let H := hostsFromOldBags (oldEdges old) (oldBagsOf old) (oldBagsOf_cover old path)
    (oldEdges_loopless old unit)
  let host := (H.host i).val
  let p := put s 6 (marks host)
  obtain ⟨u,hu,A⟩ := indexedHostCarry_runs s 1 0 5 6 old path unit i old.n edges bags idx le_rfl
  try dsimp only at hu A
  rw [h6,List.append_nil] at A
  have B := WidthPaper.ReductionComplete.Normalize.pushOffset_runs p 5 i.val
    ((put_other _ (by decide) _).trans idx) ((put_other _ (by decide) _).trans h7)
    ((put_other _ (by decide) _).trans h9) (by decide) (by decide)
  obtain ⟨t,ht,C⟩ := tickWithSite_runs s host (i.val+1) E.length (old.n*(L+1))
    old.bags.length w f m (H.host i).isLt.le (Nat.succ_le_succ i.isLt.le)
  try dsimp only at C ht
  have e := edgeTick_as_scalar (L:=L) (S:=S) (Δ:=Δ) H i
  change (edgeTick (L:=L) (s:=S) (Δ:=Δ) H i).val = tickValue host (E.length+2)
    (i.val+1) (old.n*(L+1)+1) (old.n*(L+1)) at e
  rw [← e] at C
  have hu' := hu.trans (indexedHostCarryCost_bounded (numericBags old)
    (positiveRowsWire (scheduledEdges old path)).length i.val E.length E[i].1.val E[i].2.val
    old.n i.isLt.le E[i].1.isLt.le E[i].2.isLt.le)
  exact ⟨u+(6*i.val+4)+t,
    by simpa only [Nat.add_assoc] using Nat.add_le_add (Nat.add_le_add_right hu' (6*i.val+4)) ht,
    Block.seq_run (Block.seq_run A B) C⟩

#print axioms liveClosingTick_runs
#print axioms liveOldEdgeTick_runs
end WidthPaper.ReductionComplete.Normalize
