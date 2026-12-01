import SignedCompactSlots
import SignedOrdinalLoop
import SignedClearFields

set_option autoImplicit false

namespace WidthPaper.ReductionComplete.Normalize

open FinalHard.Blocks StackWire ReadTwo SignedLift CNFLayout

open private WidthPaper.ReductionComplete.Normalize.exitPlan from SignedExitCarry

private abbrev oldEdgeLeft := firstBanks 30 86

private def oldEdgeStep : Block 118 :=
  (exitClockAfter false (compactClock 13) 28 4 18).seq
    ((placeCompact12 (writeTapeOrdinal (d:=30) 18 21)).seq
      (placeCompactLocal ((changeOne 22 (.push true)).seq (clear 18))))

def nativeOldEdgeLoop : Block 118 := ordinaryOrdinalLoop oldEdgeStep (oldEdgeLeft 28) (oldEdgeLeft 29)

def oldEdgePrefix (s : Store 30) (xs : List Nat) (n i : Nat) : Store 30 :=
  put (put s 21 ((vertexRecords (xs.take i)).reverse++s 21)) 22 (marks (n+i))

def oldEdgeTickCap (s : Store 30) (old : PathInstance) (path : old.ValidPath) (L i : Nat) : Nat :=
  let E := oldSorted old path
  let U := old.bags.length+(E.length+2)+(old.n*(L+1)+1)
  callBound 86 (pullPlanTime (WidthPaper.ReductionComplete.Normalize.exitPlan (compactClock 13) 28 4) s+
    (indexedHostCarryCost (numericBags old) (positiveRowsWire (scheduledEdges old path)).length
      E.length old.n old.n old.n+6*i+4+tickAfterBudget U U U U U))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem oldEdgeStep_runs (s : Store 30) (old : PathInstance) (path : old.ValidPath)
    (unit : old.UnitFree) (L S Δ : Nat) (i : Fin (oldSorted old path).length) (n : Nat)
    (src : CompactInputs s old path L S)
    (index : s 28=marks i.val) (events : s 22=marks n) (root : s 18=[]) :
    let H := hostsFromOldBags (oldEdges old) (oldBagsOf old) (oldBagsOf_cover old path)
      (oldEdges_loopless old unit)
    let τ := (edgeTick (L:=L) (s:=S) (Δ:=Δ) H i).val
    ∃ t ≤ oldEdgeTickCap s old path L i.val+writeTapeOrdinalCost τ+2+(3*τ+1),
      oldEdgeStep.Run (twoStores s (emptyStore 86)) t
        (twoStores (put (put s 21 ((scalarRecord (.inr τ)).reverse++s 21)) 22 (marks (n+1)))
          (emptyStore 86)) := by
  dsimp only
  let H := hostsFromOldBags (oldEdges old) (oldBagsOf old) (oldBagsOf_cover old path)
    (oldEdges_loopless old unit)
  let τ := (edgeTick (L:=L) (s:=S) (Δ:=Δ) H i).val
  let r := put s 18 (marks τ)
  let w := (scalarRecord (.inr τ)).reverse++s 21
  let q := put r 21 w
  let u := put q 22 (marks (n+1))
  obtain ⟨a,ha,A⟩ := oldEdgeClockAfter_runs s (compactClock 13) 28 4 18 old path unit L S Δ i
    src.bags src.edges index src.place src.micro src.all
  rw [root,List.append_nil] at A
  obtain ⟨b,hb,B⟩ := writeTapeOrdinal_runs r 18 21 τ (put_here ..)
  rw [show r 21=s 21 from put_other _ (by decide) _] at B
  have C := changeOne_run (22 : Bank 30) (.push true) q
  rw [show q 22=marks n from (put_other _ (by decide) _).trans ((put_other _ (by decide) _).trans events),
    show StackOp.apply (.push true) (marks n)=marks (n+1) from rfl] at C
  have F := clear_run (18 : Bank 30) u
  have correct : put u 18 [] = put (put s 21 w) 22 (marks (n+1)) := by
    dsimp only [u,q,r]
    rw [put_commute _ 22 18 _ _ (by decide),put_commute _ 21 18 _ _ (by decide),
      put_again,← root,put_same]
  rw [show u 18=marks τ from (put_other _ (by decide) _).trans ((put_other _ (by decide) _).trans (put_here ..)),
    marks_len,correct] at F
  have T := Block.seq_run A (Block.seq_run (placeCompact12_runs B) (placeCompactLocal_runs (Block.seq_run C F)))
  have ha' : a ≤ oldEdgeTickCap s old path L i.val := ha
  refine ⟨a+(b+(2+(3*τ+1))),?_,T⟩
  change _ ≤ oldEdgeTickCap s old path L i.val+writeTapeOrdinalCost τ+2+(3*τ+1)
  omega

def oldEdgeTicks {N T L S Δ : Nat} {E : List (Fin N × Fin N)} (H : OldHosts E T) : List Nat :=
  (List.finRange E.length).map (fun i => (edgeTick (L:=L) (s:=S) (Δ:=Δ) H i).val)

private theorem oldEdgeFrame (p : Store 30) (i n : Nat) :
    ordinalLoopFrame (twoStores p (emptyStore 86)) (oldEdgeLeft 28) (oldEdgeLeft 29) i n =
      twoStores (put (put p 28 (marks i)) 29 (marks n)) (emptyStore 86) := by
  rw [ordinalLoopFrame,twoStores_put_first,twoStores_put_first]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4600000 in
/-- Enumerate every actual sorted old edge, append its physical edge tick,
and physically produce the exact event count. -/
theorem nativeOldEdgeLoop_runs (s : Store 30) (old : PathInstance) (path : old.ValidPath)
    (unit : old.UnitFree) (L S Δ n : Nat) (src : CompactInputs s old path L S) (root : s 18=[])
    (cap : Nat)
    (cost : ∀ (q : Store 30) (i : Fin (oldSorted old path).length),
        CompactInputs q old path L S → q 28=marks i.val → q 11=s 11 →
        oldEdgeTickCap q old path L i.val+
          writeTapeOrdinalCost (edgeTick (L:=L) (s:=S) (Δ:=Δ) (compactHosts old path unit) i).val+2+
          (3*(edgeTick (L:=L) (s:=S) (Δ:=Δ) (compactHosts old path unit) i).val+1) ≤ cap) :
    let E := oldSorted old path
    let H := hostsFromOldBags (oldEdges old) (oldBagsOf old) (oldBagsOf_cover old path)
      (oldEdges_loopless old unit)
    let xs := oldEdgeTicks (L:=L) (S:=S) (Δ:=Δ) H
    let P := fun k => twoStores (oldEdgePrefix s xs n k) (emptyStore 86)
    ∃ t ≤ (cap+5)*E.length+1,
      nativeOldEdgeLoop.Run (ordinalLoopFrame (P 0) (oldEdgeLeft 28) (oldEdgeLeft 29) 0 E.length) t
        (ordinalLoopFrame (P E.length) (oldEdgeLeft 28) (oldEdgeLeft 29) E.length 0) := by
  dsimp only
  let E := oldSorted old path
  let H := hostsFromOldBags (oldEdges old) (oldBagsOf old) (oldBagsOf_cover old path)
    (oldEdges_loopless old unit)
  let xs := oldEdgeTicks (L:=L) (S:=S) (Δ:=Δ) H
  let P := fun k => twoStores (oldEdgePrefix s xs n k) (emptyStore 86)
  have one (k : Nat) (lt : k<E.length) : ∃ t ≤ cap,
    oldEdgeStep.Run (ordinalLoopFrame (P k) (oldEdgeLeft 28) (oldEdgeLeft 29) k (E.length-k)) t
      (ordinalLoopFrame (P (k+1)) (oldEdgeLeft 28) (oldEdgeLeft 29) k (E.length-k)) := by
    let i : Fin E.length := ⟨k,lt⟩
    let τ := (edgeTick (L:=L) (s:=S) (Δ:=Δ) H i).val
    let q := put (put (oldEdgePrefix s xs n k) 28 (marks k)) 29 (marks (E.length-k))
    have keep (j : Bank 30) (x : j≠21) (y : j≠22) (z : j≠28) (w : j≠29) : q j=s j :=
      (put_other _ w _).trans ((put_other _ z _).trans ((put_other _ y _).trans (put_other _ x _)))
    have inputs : CompactInputs q old path L S :=
      (((src.put 21 _ (by decide)).put 22 _ (by decide)).put 28 _ (by decide)).put 29 _ (by decide)
    have read : q 28=marks k := (put_other _ (by decide) _).trans (put_here ..)
    have nread : q 22=marks (n+k) :=
      (put_other _ (by decide) _).trans ((put_other _ (by decide) _).trans (put_here ..))
    obtain ⟨t,ht,A⟩ := oldEdgeStep_runs q old path unit L S Δ i (n+k) inputs read nread
      ((keep 18 (by decide) (by decide) (by decide) (by decide)).trans root)
    have lim : t≤cap := ht.trans (cost q i inputs read (keep 11 (by decide) (by decide) (by decide) (by decide)))
    have split : xs.take (k+1)=xs.take k++[τ] := by
      have len : k<xs.length := by simpa only [xs,oldEdgeTicks,List.length_map,List.length_finRange] using lt
      rw [List.take_succ_eq_append_getElem len]
      have check : xs[k]=τ := by
        dsimp only [xs,oldEdgeTicks,τ]
        rw [List.getElem_map,List.getElem_finRange]
        apply congrArg (fun j : Fin E.length => (edgeTick (L:=L) (s:=S) (Δ:=Δ) H j).val)
        exact Fin.ext rfl
      rw [check]
    have record : (vertexRecords (xs.take (k+1))).reverse++s 21 =
        (scalarRecord (.inr τ)).reverse++((vertexRecords (xs.take k)).reverse++s 21) := by
      rw [split]
      simp only [vertexRecords,scalarStream,List.map_append,List.map_cons,List.map_nil,
        List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.reverse_append,List.append_assoc]
    have e : put (put q 21 ((scalarRecord (.inr τ)).reverse++q 21)) 22 (marks (n+k+1)) =
        put (put (oldEdgePrefix s xs n (k+1)) 28 (marks k)) 29 (marks (E.length-k)) := by
      funext j
      fin_cases j <;> simp [q,oldEdgePrefix,put,record,Nat.add_assoc]
    rw [e] at A
    rw [oldEdgeFrame,oldEdgeFrame]
    exact ⟨t,lim,A⟩
  have E' := ordinaryOrdinalLoop_runs oldEdgeStep (oldEdgeLeft 28) (oldEdgeLeft 29) (by decide)
    P 0 E.length cap (by simpa only [Nat.zero_add] using one)
  simpa only [Nat.zero_add] using E'

#print axioms nativeOldEdgeLoop_runs
end WidthPaper.ReductionComplete.Normalize
