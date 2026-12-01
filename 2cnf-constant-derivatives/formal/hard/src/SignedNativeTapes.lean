import SignedOuterGroupLoop
import SignedEdgeTapeLoop
import SignedCompactInit

set_option autoImplicit false

namespace WidthPaper.ReductionComplete.Normalize

open FinalHard.Blocks StackWire ReadTwo SignedLift CNFLayout

open private WidthPaper.ReductionComplete.Normalize.oldEdgeFrame from SignedEdgeTapeLoop

private abbrev tapeLeft := firstBanks 30 86

structure TapeFront (s : Store 30) (old : PathInstance) (path : old.ValidPath) (L S : Nat) : Prop where
  bags : s 0=(bagTable (numericBags old)).reverse
  edges : s 1=(positiveRowsWire (scheduledEdges old path)).reverse
  matching : s 2=(numericCNFWire (matchingRows ((oldSorted old path).map bareEdgeIds) (L+1) S)).reverse
  size : s 3=marks (L+1)
  all : s 4=marks (old.n*(L+1))
  fresh : ∀ j : Bank 30, 4 < j.val → s j=[]

def nativeTapes : Block 118 :=
  prepareCompactDimensions.seq (nativeGroupLoop.seq nativeOldEdgeLoop)

private theorem endpointWidth (xs : List NumericInterval) :
    (tapeEventFields xs).length=2*xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [tapeEventFields,List.flatMap_cons,List.length_append,List.length_cons,List.length_nil]
    change 2+(tapeEventFields xs).length=2*(xs.length+1)
    omega

private theorem scalarVertex_append (a b : List Nat) :
    vertexRecords (a++b)=vertexRecords a++vertexRecords b := by
  simp only [vertexRecords,scalarStream,List.map_append,List.flatMap_append]

private theorem dimensions_preserve (s : Store 30) (M NB T : Nat)
    (i : Bank 30) (h5 : i≠5) (h6 : i≠6) (h7 : i≠7) (h8 : i≠8) (h10 : i≠10) (h12 : i≠12) (h29 : i≠29) :
    compactDimensions s M NB T i=s i :=
  (put_other _ h10 _).trans ((put_other _ h29 _).trans ((put_other _ h12 _).trans
    ((put_other _ h7 _).trans ((put_other _ h6 _).trans ((put_other _ h8 _).trans (put_other _ h5 _))))))

private theorem prefixGlobal_zero (p : Store 30) (G : List (List NumericInterval)) (N B : Nat)
    (p11 : p 11=[]) (p12 : p 12=marks (N*B)) (p15 : p 15=[]) (p22 : p 22=[]) :
    globalGroupStore p G N B 0=p := by
  funext j
  fin_cases j <;> simp [globalGroupStore,intervalTable,tapeEventFields,vertexRecords,scalarStream,
    p11,p12,p15,p22,show marks 0=[] from rfl]

structure TapeCostWitness (old : PathInstance) (path : old.ValidPath) (unit : old.UnitFree)
    {L S Δ : Nat} (hS : 2 ≤ S) (fit : ∀ v, degree (oldSorted old path) v ≤ Δ) (size : L+1=block S Δ) where
  ent : Nat
  row : Nat
  group : Nat
  edge : Nat
  entryBound : ∀ (v : Fin old.n) (q : Store 30) (slot : Bank 30) (j : Fin (L+1)),
    CompactInputs q old path L S → q 11=marks v.val → q slot=marks j.val →
    compactEnterBudget q slot old path (L+1) v.val j.val (deadline hS fit size v j) ≤ ent
  rowBound : ∀ (v : Fin old.n) (j : Fin (L+1)),
    intervalBoundCost ent j.val (L+1) (closeTick (L:=L) (compactHosts old path unit) v).val+
      intervalBytesCost (timedIntervalRow (timedWalk hS fit size (compactHosts old path unit)) ⟨v,j⟩)
        (old.bags.length*((oldSorted old path).length+2)*(old.n*(L+1)+1)) ≤ row
  groupBound : ∀ (v : Fin old.n) (q : Store 30), CompactInputs q old path L S →
    q 28=[] → q 11=marks v.val → groupOnceCost (groupClosingCost q old path L v.val) row (L+1)
      (closeTick (L:=L) (compactHosts old path unit) v).val ≤ group
  edgeBound : ∀ (q : Store 30) (i : Fin (oldSorted old path).length),
    CompactInputs q old path L S → q 28=marks i.val → q 11=marks old.n →
    oldEdgeTickCap q old path L i.val+
      writeTapeOrdinalCost (edgeTick (L:=L) (s:=S) (Δ:=Δ) (compactHosts old path unit) i).val+2+
      (3*(edgeTick (L:=L) (s:=S) (Δ:=Δ) (compactHosts old path unit) i).val+1) ≤ edge

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5200000 in
/-- Generate every retained input to the dense compact-bag scan from the
existing physical old/matching tables. The four outputs are generated on
one fixed ordinary execution: intervals, exact events, count and horizon. -/
theorem nativeTapes_runs (s : Store 30) (old : PathInstance) (path : old.ValidPath)
    (unit : old.UnitFree) {L S Δ : Nat}
    (hS : 2 ≤ S) (fit : ∀ v, degree (oldSorted old path) v ≤ Δ) (size : L+1=block S Δ)
    (front : TapeFront s old path L S) (U : Nat) (Ncap : old.n ≤ U)
    (cost : TapeCostWitness old path unit hS fit size) :
    let E := oldSorted old path
    let T := old.bags.length
    let H := compactHosts old path unit
    let W := timedWalk hS fit size H
    let edge := edgeTick (L:=L) (s:=S) (Δ:=Δ) H
    let horizon := T*(E.length+2)*(old.n*(L+1)+1)
    ∃ t  ≤  compactDimensionsCost (numericBags old) (positiveRowsWire (scheduledEdges old path)).length
        E.length (old.n*(L+1)) T old.n U + ((cost.group+1)*old.n+1)+((cost.edge+5)*E.length+1),
      ∃ q : Store 30,
      nativeTapes.Run (twoStores s (emptyStore 86)) t (twoStores q (emptyStore 86)) ∧
      q 20=(intervalTable (scheduleIntervals W)).reverse ∧
      q 21=(vertexRecords (scheduleEndpoints W edge)).reverse ∧
      q 22=marks (scheduleEndpoints W edge).length ∧ q 10=marks horizon := by
  dsimp only
  let E := oldSorted old path
  let M := E.length
  let T := old.bags.length
  let B := L+1
  let NB := old.n*B
  let H := compactHosts old path unit
  let W := timedWalk hS fit size H
  let edge := edgeTick (L:=L) (s:=S) (Δ:=Δ) H
  let G := scheduleGroups W
  let P := compactDimensions s M NB T
  let Q := globalGroupStore P G old.n B old.n
  let edges := oldEdgeTicks (L:=L) (S:=S) (Δ:=Δ) H
  let D := put (put (oldEdgePrefix Q edges (2*NB) M) 28 (marks M)) 29 []
  have blank (j : Bank 30) (h : j ∈ ([5,6,7,8,9,10,12,29,31] : List (Bank 30))) : s j=[] := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> exact front.fresh _ (by decide)
  obtain ⟨a,ha,A⟩ := prepareCompactDimensions_runs s old path NB U Ncap front.bags front.edges front.all blank
  have kp (i : Bank 30) (h5 : i≠5) (h6 : i≠6) (h7 : i≠7) (h8 : i≠8) (h10 : i≠10)
      (h12 : i≠12) (h29 : i≠29) : P i=s i := dimensions_preserve s M NB T i h5 h6 h7 h8 h10 h12 h29
  have pars : CompactInputs P old path L S := by
    refine ⟨?_,?_,?_,?_,?_,rfl,rfl,rfl⟩
    · exact (kp 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans front.bags
    · exact (kp 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans front.edges
    · exact (kp 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans front.matching
    · exact (kp 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans front.size
    · exact (kp 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans front.all
  have pBlank (i : Bank 30) (small : (4 : Nat) < i.val) (h5 : i≠5) (h6 : i≠6) (h7 : i≠7) (h8 : i≠8)
      (h10 : i≠10) (h12 : i≠12) (h29 : i≠29) : P i=[] :=
    (kp i h5 h6 h7 h8 h10 h12 h29).trans (front.fresh i small)
  have p28 : P 28=[] := pBlank 28 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide)
  have pre : ∀ i ∈ ([9,13,14,16,17,18,19,27] : List (Bank 30)), P i=[] := by
    intro i hi
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
    rcases hi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      apply pBlank <;> decide
  obtain ⟨b,hb,B'⟩ := nativeGroupLoop_runs P old path unit hS fit size pars pre cost.ent cost.row cost.group
    cost.entryBound cost.rowBound (fun v q inp q28 q11 => cost.groupBound v q inp (q28.trans p28) q11)
  try dsimp only at B'
  have zero : globalGroupStore P G old.n B 0=P :=
    prefixGlobal_zero P G old.n B
      (pBlank 11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
      rfl
      (pBlank 15 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
      (pBlank 22 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  rw [zero] at B'
  have Qkeep (i : Bank 30) (b₁ : i≠11) (b₂ : i≠12) (b₃ : i≠15) (b₄ : i≠20) (b₅ : i≠21)
      (b₆ : i≠22) : Q i=P i := by simp [Q,globalGroupStore,b₁,b₂,b₃,b₄,b₅,b₆]
  have parsQ : CompactInputs Q old path L S := pars.keep (fun j h => by
    have k (n : Bank 30) (u : (7 : Nat)<n.val) : j≠n := by
      intro e
      exact (Nat.not_lt_of_ge h) (e.symm ▸ u)
    apply Qkeep <;> apply k <;> decide)
  obtain ⟨c,hc,C⟩ := nativeOldEdgeLoop_runs Q old path unit L S Δ (2*NB) parsQ
    ((Qkeep 18 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans (pre 18 (by decide)))
    cost.edge (fun q i src ord vr => cost.edgeBound q i src ord (vr.trans rfl))
  try dsimp only at C
  rw [WidthPaper.ReductionComplete.Normalize.oldEdgeFrame,WidthPaper.ReductionComplete.Normalize.oldEdgeFrame] at C
  have q22 : Q 22=marks (2*NB) := rfl
  have q28 : Q 28=[] := (Qkeep 28 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans p28
  have q29 : Q 29=marks M := (Qkeep 29 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans rfl
  have q0 : oldEdgePrefix Q edges (2*NB) 0=Q := by
    unfold oldEdgePrefix
    rw [show (vertexRecords (edges.take 0)).reverse++Q 21=Q 21 from rfl,put_same]
    have cnt : marks (2*NB+0)=Q 22 := q22.symm
    rw [cnt,put_same]
  have add28 : put Q 28 (marks 0)=Q := by
    have val : marks 0 = Q 28 := q28.symm
    rw [val,put_same]
  have add29 : put Q 29 (marks M)=Q := by rw [← q29,put_same]
  have initEdges : put (put (oldEdgePrefix Q edges (2*NB) 0) 28 (marks 0)) 29 (marks M)=Q := by
    rw [q0,add28,add29]
  change nativeOldEdgeLoop.Run
    (twoStores (put (put (oldEdgePrefix Q edges (2*NB) 0) 28 (marks 0)) 29 (marks M)) (emptyStore 86))
    c (twoStores D (emptyStore 86)) at C
  rw [initEdges] at C
  have tailEq : (G.take old.n).flatten=scheduleIntervals W := by
    have n : old.n≥G.length := by simp [G,scheduleGroups]
    rw [List.take_of_length_le n,scheduleGroups_flatten]
  have Q20 : Q 20=(intervalTable (scheduleIntervals W)).reverse := by
    change (intervalTable ((G.take old.n).flatten)).reverse++P 20=_
    rw [tailEq,pBlank 20 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      List.append_nil]
  have Q21 : Q 21=(vertexRecords (tapeEventFields (scheduleIntervals W))).reverse := by
    change (vertexRecords (tapeEventFields ((G.take old.n).flatten))).reverse++P 21=_
    rw [tailEq,pBlank 21 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      List.append_nil]
  have edlen : edges.length=M := by
    change ((List.finRange M).map _).length=M
    rw [List.length_map,List.length_finRange]
  have Eall : edges.take M=edges := List.take_of_length_le (le_of_eq edlen)
  have length : (scheduleEndpoints W edge).length=2*NB+M := by
    change (tapeEventFields (scheduleIntervals W)++edges).length=_
    have intLen : (scheduleIntervals W).length=NB := by
      simp only [scheduleIntervals,List.length_map,List.length_finRange,NB,B]
    rw [List.length_append,endpointWidth,intLen,edlen]
  have standard' : (vertexRecords (edges.take M)).reverse++Q 21 =
      (vertexRecords (scheduleEndpoints W edge)).reverse := by
    rw [Eall,Q21]
    change _=(vertexRecords (tapeEventFields (scheduleIntervals W)++edges)).reverse
    rw [scalarVertex_append,List.reverse_append]
  have got20 : D 20=(intervalTable (scheduleIntervals W)).reverse := by
    change Q 20=_
    exact Q20
  have got21 : D 21=(vertexRecords (scheduleEndpoints W edge)).reverse := by
    change (vertexRecords (edges.take M)).reverse++Q 21=_
    exact standard'
  have got22 : D 22=marks (scheduleEndpoints W edge).length := by
    change marks (2*NB+M)=_
    rw [length]
  have got10 : D 10=marks (T*(M+2)*(NB+1)) :=
    (Qkeep 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans (put_here ..)
  have R := Block.seq_run A (Block.seq_run B' C)
  have hA : a ≤ compactDimensionsCost (numericBags old) (positiveRowsWire (scheduledEdges old path)).length
      M NB T old.n U := ha
  have hC : c ≤ (cost.edge+5)*M+1 := hc
  refine ⟨a+(b+c),?_,D,R,got20,got21,got22,got10⟩
  change _ ≤ compactDimensionsCost (numericBags old) (positiveRowsWire (scheduledEdges old path)).length
    M NB T old.n U + ((cost.group+1)*old.n+1)+((cost.edge+5)*M+1)
  omega

#print axioms nativeTapes_runs
end WidthPaper.ReductionComplete.Normalize
