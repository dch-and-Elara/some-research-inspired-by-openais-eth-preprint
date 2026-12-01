import SignedIntervalBounds
import SignedSnapshotExact

set_option autoImplicit false

namespace WidthPaper.ReductionComplete.Normalize

open FinalHard.Blocks StackWire ReadTwo SignedLift CNFLayout

def appendIntervalFields (s : Store 30) (r : NumericInterval) (eventCount : Nat) : Store 30 :=
  put (put (put s 20 (r.word.reverse++s 20)) 21
    ((vertexRecords [r.enterAt,r.stopAt]).reverse++s 21)) 22 (marks (eventCount+2))

private def emitIntervalBytes : Block 118 :=
  (placeCompact12 (writeTapeInterval (d:=30) 15 17 18 20)).seq
    ((placeCompact12 (writeTapeOrdinal (d:=30) 17 21)).seq
      ((placeCompact12 (writeTapeOrdinal (d:=30) 18 21)).seq
        (placeCompactLocal ((pushMarks 22 2).seq (clearFields [17,18])))))

def intervalRow : Block 118 := intervalBounds.seq emitIntervalBytes

def intervalBytesCost (r : NumericInterval) (H : Nat) : Nat :=
  writeTapeIntervalCost r.id r.enterAt r.stopAt+writeTapeOrdinalCost r.enterAt+
    writeTapeOrdinalCost r.stopAt+5+((3*H+1)*2+1)

private theorem emitIntervalBytes_runs (s : Store 30) (r : NumericInterval) (n H : Nat)
    (id : s 15=marks r.id) (num : s 22=marks n) (clearA : s 17=[]) (clearB : s 18=[])
    (capA : r.enterAt  ≤  H) (capB : r.stopAt  ≤  H) :
    let start := put (put s 17 (marks r.enterAt)) 18 (marks r.stopAt)
    ∃ t  ≤  intervalBytesCost r H,
      emitIntervalBytes.Run (twoStores start (emptyStore 86)) t
        (twoStores (appendIntervalFields s r n) (emptyStore 86)) := by
  dsimp only
  let a := put (put s 17 (marks r.enterAt)) 18 (marks r.stopAt)
  let b := put a 20 (r.word.reverse++s 20)
  let f := (scalarRecord (.inr r.enterAt)).reverse
  let g := (scalarRecord (.inr r.stopAt)).reverse
  let c := put b 21 (f++s 21)
  let d := put c 21 (g++(f++s 21))
  let p := put d 22 (marks (n+2))
  have keepA (i : Bank 30) (h17 : i ≠ 17) (h18 : i ≠ 18) : a i=s i :=
    (put_other _ h18 _).trans (put_other _ h17 _)
  have bx (i : Bank 30) (h : i ≠ 20) : b i=a i := put_other _ h _
  have cx (i : Bank 30) (h : i ≠ 21) : c i=b i := put_other _ h _
  have dx (i : Bank 30) (h : i ≠ 21) : d i=c i := put_other _ h _
  have px (i : Bank 30) (h : i ≠ 22) : p i=d i := put_other _ h _
  have readA : a 17=marks r.enterAt := (put_other _ (by decide) _).trans (put_here ..)
  have readB : a 18=marks r.stopAt := put_here ..
  obtain ⟨x,hx,X⟩ := writeTapeInterval_runs a 15 17 18 20 r
    ((keepA 15 (by decide) (by decide)).trans id) readA readB
  rw [keepA 20 (by decide) (by decide)] at X
  obtain ⟨y,hy,Y⟩ := writeTapeOrdinal_runs b 17 21 r.enterAt
    ((bx 17 (by decide)).trans readA)
  rw [(bx 21 (by decide)).trans (keepA 21 (by decide) (by decide))] at Y
  obtain ⟨z,hz,Z⟩ := writeTapeOrdinal_runs c 18 21 r.stopAt
    ((cx 18 (by decide)).trans ((bx 18 (by decide)).trans readB))
  have rf : c 21=f++s 21 := put_here ..
  rw [rf] at Z
  have C := pushMarks_run (22 : Bank 30) 2 d
  have before22 : d 22=marks n :=
    (dx 22 (by decide)).trans ((cx 22 (by decide)).trans ((bx 22 (by decide)).trans
      ((keepA 22 (by decide) (by decide)).trans num)))
  rw [before22,marks_concat,Nat.add_comm 2 n] at C
  have cleanBound : ∀ j ∈ ([17,18] : List (Bank 30)), (p j).length  ≤  H := by
    intro j h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl
    · have read : p 17=marks r.enterAt := (px 17 (by decide)).trans ((dx 17 (by decide)).trans
        ((cx 17 (by decide)).trans ((bx 17 (by decide)).trans readA)))
      rwa [read,marks_len]
    · have read : p 18=marks r.stopAt := (px 18 (by decide)).trans ((dx 18 (by decide)).trans
        ((cx 18 (by decide)).trans ((bx 18 (by decide)).trans readB)))
      rwa [read,marks_len]
  obtain ⟨k,hk,K⟩ := clearFields_runs [17,18] p H cleanBound
  change k ≤ (3*H+1)*2+1 at hk
  have clearResult : clearedFields p [17,18] = appendIntervalFields s r n := by
    have bytes : g++(f++s 21) = (vertexRecords [r.enterAt,r.stopAt]).reverse++s 21 := by
      simp only [g,f,vertexRecords,scalarStream,List.map_cons,List.map_nil,List.flatMap_cons,
        List.flatMap_nil,List.append_nil,List.reverse_append,List.append_assoc]
    dsimp only [p,d,c,b,a]
    rw [put_again,bytes]
    funext j
    fin_cases j <;> simp [clearedFields,appendIntervalFields,put,clearA,clearB]
  rw [clearResult] at K
  have all := Block.seq_run (placeCompact12_runs X) (Block.seq_run (placeCompact12_runs Y)
    (Block.seq_run (placeCompact12_runs Z) (placeCompactLocal_runs (Block.seq_run C K))))
  exact ⟨x+(y+(z+(5+k))),by unfold intervalBytesCost; omega,all⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
/-- Physically calculate one exact manuscript interval, append its ID and
endpoints, append both actual event coordinates, and count these events
before restoring the temporary endpoint banks. -/
theorem intervalRow_runs (s : Store 30) (old : PathInstance) (path : old.ValidPath)
    (unit : old.UnitFree) {L S Δ : Nat}
    (hS : 2  ≤  S) (fit : ∀ v, degree (oldSorted old path) v  ≤  Δ) (size : L+1=block S Δ)
    (v : Fin old.n) (j : Fin (L+1)) (src : CompactInputs s old path L S)
    (rv : s 11=marks v.val) (rj : s 13=marks j.val)
    (ri : s 15=marks (numbering old.n L ⟨v,j⟩).val)
    (n : Nat) (rn : s 22=marks n)
    (t17 : s 17=[]) (t18 : s 18=[]) (t19 : s 19=[]) (t27 : s 27=[]) (t9 : s 9=[])
    (close : s 16=marks (closeTick (L:=L) (compactHosts old path unit) v).val)
    (cap : Nat)
    (clockCap : ∀ (q : Store 30) (slot : Bank 30) (j' : Fin (L+1)), CompactInputs q old path L S →
      q 11=marks v.val → q slot=marks j'.val →
      compactEnterBudget q slot old path (L+1) v.val j'.val (deadline hS fit size v j')  ≤  cap) :
    let H := hostsFromOldBags (oldEdges old) (oldBagsOf old) (oldBagsOf_cover old path)
      (oldEdges_loopless old unit)
    let E := oldSorted old path
    let W := timedWalk hS fit size H
    let interval := timedIntervalRow W ⟨v,j⟩
    let hor := old.bags.length*(E.length+2)*(old.n*(L+1)+1)
    ∃ t  ≤  intervalBoundCost cap j.val (L+1) (W.close v).val+intervalBytesCost interval hor,
      intervalRow.Run (twoStores s (emptyStore 86)) t
        (twoStores (appendIntervalFields s interval n) (emptyStore 86)) := by
  dsimp only
  let H := hostsFromOldBags (oldEdges old) (oldBagsOf old) (oldBagsOf_cover old path)
    (oldEdges_loopless old unit)
  let E := oldSorted old path
  let W := timedWalk hS fit size H
  let r := timedIntervalRow W ⟨v,j⟩
  let U := old.bags.length*(E.length+2)*(old.n*(L+1)+1)
  obtain ⟨x,hx,X⟩ := intervalBounds_runs s old path unit hS fit size v j src rv rj
    t17 t18 t19 t27 t9 close cap clockCap
  obtain ⟨y,hy,Y⟩ := emitIntervalBytes_runs s r n U ri rn t17 t18 (W.enter v j).isLt.le (stop W v j).isLt.le
  exact ⟨x+y,Nat.add_le_add hx hy,Block.seq_run X Y⟩

#print axioms intervalRow_runs
end WidthPaper.ReductionComplete.Normalize
