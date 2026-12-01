import SignedIntervalEmit
import SignedOrdinalLoop

set_option autoImplicit false

namespace WidthPaper.ReductionComplete.Normalize

open FinalHard.Blocks StackWire ReadTwo SignedLift CNFLayout

private abbrev innerLeft := firstBanks 30 86

def originalGroupIntervals {N L T : Nat} (W : Walk (Fin N) L T) (v : Fin N) : List NumericInterval :=
  (List.finRange (L+1)).map (fun j => timedIntervalRow W ⟨v,j⟩)

def tapeEventFields (xs : List NumericInterval) : List Nat :=
  xs.flatMap (fun r => [r.enterAt,r.stopAt])

private def groupCopyBody : Block 118 :=
  intervalRow.seq (placeCompactLocal ((changeOne 15 (.push true)).seq (changeOne 12 .pop)))

def nativeGroupInner : Block 118 := ordinaryOrdinalLoop groupCopyBody (innerLeft 13) (innerLeft 14)

def groupPrefixStore (s : Store 30) (xs : List NumericInterval) (n base remaining j : Nat) : Store 30 :=
  fun i => if i=20 then (intervalTable (xs.take j)).reverse++s 20
    else if i=21 then (vertexRecords (tapeEventFields (xs.take j))).reverse++s 21
    else if i=22 then marks (n+2*j)
    else if i=15 then marks (base+j)
    else if i=12 then marks (remaining-j)
    else s i

private theorem groupPrefix_keep (s : Store 30) (xs : List NumericInterval) (n base remaining j : Nat)
    (i : Bank 30) (f : i≠20) (g : i≠21) (h : i≠22) (r : i≠15) (c : i≠12) :
    groupPrefixStore s xs n base remaining j i=s i := by simp [groupPrefixStore,f,g,h,r,c]

private theorem groupFrame (p : Store 30) (i n : Nat) :
    ordinalLoopFrame (twoStores p (emptyStore 86)) (innerLeft 13) (innerLeft 14) i n =
      twoStores (put (put p 13 (marks i)) 14 (marks n)) (emptyStore 86) := by
  rw [ordinalLoopFrame,twoStores_put_first,twoStores_put_first]

private theorem updateGlobalCopy (s : Store 30) (m n : Nat)
    (hm : s 15=marks m) (hn : s 12=marks (n+1)) :
    ((changeOne (15 : Bank 30) (.push true)).seq (changeOne 12 .pop)).Run s 4
      (put (put s 15 (marks (m+1))) 12 (marks n)) := by
  let q := put s 15 (marks (m+1))
  have A := changeOne_run (15 : Bank 30) (.push true) s
  rw [hm,show StackOp.apply (.push true) (marks m)=marks (m+1) from rfl] at A
  have B := changeOne_run (12 : Bank 30) .pop q
  rw [show q 12=marks (n+1) from (put_other _ (by decide) _).trans hn,
    show StackOp.apply .pop (marks (n+1))=marks n from rfl] at B
  exact Block.seq_run A B

theorem groupIntervals_take_succ {N L T : Nat} (W : Walk (Fin N) L T) (v : Fin N)
    (j : Fin (L+1)) :
    (originalGroupIntervals W v).take (j.val+1) =
      (originalGroupIntervals W v).take j.val ++ [timedIntervalRow W ⟨v,j⟩] := by
  have len : j.val<(originalGroupIntervals W v).length := by
    simpa only [originalGroupIntervals,List.length_map,List.length_finRange] using j.isLt
  rw [List.take_succ_eq_append_getElem len]
  have e : (originalGroupIntervals W v)[j.val] = timedIntervalRow W ⟨v,j⟩ := by
    unfold originalGroupIntervals
    rw [List.getElem_map,List.getElem_finRange]
    apply congrArg (fun k : Fin (L+1) => timedIntervalRow W ⟨v,k⟩)
    exact Fin.ext rfl
  rw [e]

private theorem passedRow (s : Store 30) {N L T : Nat} (W : Walk (Fin N) L T)
    (v : Fin N) (j : Fin (L+1)) (n base remain localFuel : Nat) :
    let xs := originalGroupIntervals W v
    let rr := timedIntervalRow W ⟨v,j⟩
    let p := put (put (groupPrefixStore s xs n base remain j.val) 13 (marks j.val)) 14 (marks localFuel)
    let pp := put (put (groupPrefixStore s xs n base remain (j.val+1)) 13 (marks j.val)) 14 (marks localFuel)
    put (put (appendIntervalFields p rr (n+2*j.val)) 15 (marks (base+j.val+1))) 12
      (marks (remain-(j.val+1))) = pp := by
  dsimp only
  let xs := originalGroupIntervals W v
  let rr := timedIntervalRow W ⟨v,j⟩
  have intWords : (intervalTable (xs.take (j.val+1))).reverse++s 20 =
      rr.word.reverse++((intervalTable (xs.take j.val)).reverse++s 20) := by
    rw [show xs.take (j.val+1)=xs.take j.val++[rr] from groupIntervals_take_succ W v j]
    simp only [intervalTable,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,
      List.append_nil,List.reverse_append,List.append_assoc]
  have events : (vertexRecords (tapeEventFields (xs.take (j.val+1)))).reverse++s 21 =
      (vertexRecords [rr.enterAt,rr.stopAt]).reverse++
        ((vertexRecords (tapeEventFields (xs.take j.val))).reverse++s 21) := by
    rw [show xs.take (j.val+1)=xs.take j.val++[rr] from groupIntervals_take_succ W v j]
    simp only [tapeEventFields,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil,
      vertexRecords,scalarStream,List.map_append,List.reverse_append,List.append_assoc]
  have c : n+2*j.val+2=n+2*(j.val+1) := by omega
  have m : base+j.val+1=base+(j.val+1) := by omega
  funext i
  fin_cases i <;> simp [appendIntervalFields,groupPrefixStore,put,xs,rr,intWords,events,c,m]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5500000 in
/-- Start with one true group-closing coordinate and B genuine slot marks.
The loop physically consumes one global mark per row and visits each local
slot exactly once, appending both reverse tapes in the exact order. -/
theorem nativeGroupInner_runs (s : Store 30) (old : PathInstance) (path : old.ValidPath)
    (unit : old.UnitFree) {L S Δ : Nat}
    (hS : 2 ≤ S) (fit : ∀ v, degree (oldSorted old path) v ≤ Δ) (size : L+1=block S Δ)
    (v : Fin old.n) (src : CompactInputs s old path L S) (rv : s 11=marks v.val)
    (n remaining : Nat) (enough : L+1 ≤ remaining)
    (t17 : s 17=[]) (t18 : s 18=[]) (t19 : s 19=[]) (t27 : s 27=[]) (t9 : s 9=[])
    (close : s 16=marks (closeTick (L:=L) (compactHosts old path unit) v).val)
    (cap bound : Nat)
    (clockCap : ∀ (q : Store 30) (slot : Bank 30) (j' : Fin (L+1)), CompactInputs q old path L S →
      q 11=marks v.val → q slot=marks j'.val →
      compactEnterBudget q slot old path (L+1) v.val j'.val (deadline hS fit size v j') ≤ cap)
    (capRow : ∀ j : Fin (L+1),
        intervalBoundCost cap j.val (L+1) (closeTick (L:=L) (compactHosts old path unit) v).val+
          intervalBytesCost (timedIntervalRow (timedWalk hS fit size (compactHosts old path unit)) ⟨v,j⟩)
            (old.bags.length*((oldSorted old path).length+2)*(old.n*(L+1)+1)) ≤ bound) :
    let H := hostsFromOldBags (oldEdges old) (oldBagsOf old) (oldBagsOf_cover old path)
      (oldEdges_loopless old unit)
    let W := timedWalk hS fit size H
    let xs := originalGroupIntervals W v
    let base := v.val*(L+1)
    let state := fun j => twoStores (groupPrefixStore s xs n base remaining j) (emptyStore 86)
    ∃ t ≤ (bound+4+5)*(L+1)+1,
      nativeGroupInner.Run (ordinalLoopFrame (state 0) (innerLeft 13) (innerLeft 14) 0 (L+1)) t
        (ordinalLoopFrame (state (L+1)) (innerLeft 13) (innerLeft 14) (L+1) 0) := by
  dsimp only
  let H := hostsFromOldBags (oldEdges old) (oldBagsOf old) (oldBagsOf_cover old path)
    (oldEdges_loopless old unit)
  let W := timedWalk hS fit size H
  let xs := originalGroupIntervals W v
  let base := v.val*(L+1)
  let state := fun j => twoStores (groupPrefixStore s xs n base remaining j) (emptyStore 86)
  have ne : (innerLeft 13) ≠ (innerLeft 14) := by decide
  have item (i : Nat) (hi : i<L+1) : ∃ t ≤ bound+4,
      groupCopyBody.Run (ordinalLoopFrame (state i) (innerLeft 13) (innerLeft 14) i (L+1-i)) t
        (ordinalLoopFrame (state (i+1)) (innerLeft 13) (innerLeft 14) i (L+1-i)) := by
    let j : Fin (L+1) := ⟨i,hi⟩
    let p := put (put (groupPrefixStore s xs n base remaining i) 13 (marks i)) 14 (marks (L+1-i))
    let rr := timedIntervalRow W ⟨v,j⟩
    let q := appendIntervalFields p rr (n+2*i)
    have keep (k : Bank 30) (h₁ : k≠13) (h₂ : k≠14) (f : k≠20) (g : k≠21)
        (h : k≠22) (r : k≠15) (c : k≠12) : p k=s k :=
      (put_other _ h₂ _).trans ((put_other _ h₁ _).trans (groupPrefix_keep s xs n base remaining i k f g h r c))
    have inputs : CompactInputs p old path L S := src.keep (fun k hk => by
      have out (j' : Bank 30) (big : (7 : Nat)<j'.val) : k≠j' := by
        intro e
        exact (Nat.not_lt_of_ge hk) (e.symm ▸ big)
      apply keep <;> apply out <;> decide)
    have reg (k : Bank 30) (h₁ : k≠13) (h₂ : k≠14) :
        p k=groupPrefixStore s xs n base remaining i k :=
      (put_other _ h₂ _).trans (put_other _ h₁ _)
    have cur15 : p 15=marks (base+i) := (reg 15 (by decide) (by decide)).trans rfl
    have cur12 : p 12=marks (remaining-i) := (reg 12 (by decide) (by decide)).trans rfl
    have cur22 : p 22=marks (n+2*i) := (reg 22 (by decide) (by decide)).trans rfl
    have cur13 : p 13=marks i := (put_other _ (by decide) _).trans (put_here ..)
    have c16 : p 16=s 16 := keep 16 (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)
    have vz : (numbering old.n L ⟨v,j⟩).val=base+i := by
      change i+(L+1)*v.val=v.val*(L+1)+i
      rw [Nat.mul_comm (L+1) v.val,Nat.add_comm]
    obtain ⟨t,ht,R⟩ := intervalRow_runs p old path unit hS fit size v j inputs
      ((keep 11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans rv)
      cur13 (cur15.trans (congrArg marks vz.symm)) (n+2*i) cur22
      ((keep 17 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans t17)
      ((keep 18 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans t18)
      ((keep 19 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans t19)
      ((keep 27 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans t27)
      ((keep 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans t9)
      (c16.trans close) cap clockCap
    have q15 : q 15=marks (base+i) :=
      (put_other _ (by decide) _).trans ((put_other _ (by decide) _).trans
        ((put_other _ (by decide) _).trans cur15))
    have q12 : q 12=marks (remaining-(i+1)+1) := by
      have z : remaining-i=remaining-(i+1)+1 := by omega
      rw [← z]
      exact (put_other _ (by decide) _).trans ((put_other _ (by decide) _).trans
        ((put_other _ (by decide) _).trans cur12))
    have A := updateGlobalCopy q (base+i) (remaining-(i+1)) q15 q12
    have B := passedRow s W v j n base remaining (L+1-i)
    rw [B] at A
    rw [groupFrame,groupFrame]
    exact ⟨t+4,Nat.add_le_add_right (ht.trans (capRow j)) _,Block.seq_run R (placeCompactLocal_runs A)⟩
  have exec := ordinaryOrdinalLoop_runs groupCopyBody (innerLeft 13) (innerLeft 14) ne state 0 (L+1) (bound+4)
    (by simpa only [Nat.zero_add] using item)
  simpa only [Nat.zero_add] using exec

#print axioms nativeGroupInner_runs
end WidthPaper.ReductionComplete.Normalize
