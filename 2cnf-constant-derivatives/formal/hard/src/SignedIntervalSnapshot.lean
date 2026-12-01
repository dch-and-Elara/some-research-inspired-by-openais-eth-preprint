import SignedReadInterval
import SignedClearFields
import SignedOrderedComparison

set_option autoImplicit false

namespace WidthPaper.ReductionComplete.Normalize

open FinalHard.Blocks StackWire ReadTwo

private abbrev snapshotLeft := firstBanks 12 12

def intervalSnapshotStore (wire : Word) (event count : Nat) (payload : Word) : Store 12 :=
  fun j => if j = 0 then wire else if j = 1 then marks event else if j = 8 then payload
    else if j = 10 then marks count else []

private def addSnapshotVertex : Block 12 :=
  (copyScalarAt 3 8 7 9 (by decide) (by decide) (by decide)).seq
    (changeOne 10 (.push true))

private def snapshotTest (z : Tops 12) : Bool :=
  !yesAt 6 z && !yesAt 12 z

private def snapshotGate : Block 12 :=
  Block.test snapshotTest addSnapshotVertex Block.skip

private def snapshotErase : List (Bank 12) := [3,4,5,6,12]

def intervalSnapshotStep : Block 26 :=
  (liftBlock snapshotLeft readIntervalRecord).seq
    ((lessAfter (d:=12) 1 4 6).seq ((lessAfter (d:=12) 5 1 12).seq
      (liftBlock snapshotLeft (snapshotGate.seq (clearFields snapshotErase)))))

private theorem boolAt (s : Store 12) (i : Bank 12) (b : Bool) (h : s i = [b]) :
    yesAt i (tops s) = b := by
  change ((s i).head? == some true)=b
  rw [h]
  cases b <;> rfl

private def addSelected (s : Store 12) (id n : Nat) (out : Word) : Store 12 :=
  put (put s 8 ((scalarRecord (.inr id)).reverse++out)) 10 (marks (n+1))

private theorem addSnapshotVertex_runs (s : Store 12) (id n : Nat) (out : Word)
    (idx : s 3 = marks id) (cnt : s 10 = marks n) (wr : s 8 = out) (a : s 7 = []) (b : s 9 = []) :
    addSnapshotVertex.Run s (8*id+8) (addSelected s id n out) := by
  have R := copyScalarAt_runs (3 : Bank 12) 8 7 9
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) s id idx a b
  rw [wr] at R
  let q := put s 8 ((scalarRecord (.inr id)).reverse++out)
  have L := changeOne_run (10 : Bank 12) (.push true) q
  rw [show q 10=marks n from (put_other _ (by decide) _).trans cnt,
    show StackOp.apply (.push true) (marks n) = marks (n+1) from rfl] at L
  have run := Block.seq_run R L
  simpa only [Nat.add_assoc,addSelected] using run

private theorem snapshotTest_exact (q : Store 12) (r : NumericInterval) (t : Nat)
    (a : q 6 = [decide (t<r.enterAt)]) (b : q 12 = [decide (r.stopAt<t)]) :
    snapshotTest (tops q) = r.active t := by
  unfold snapshotTest
  rw [boolAt q 6 _ a,boolAt q 12 _ b]
  apply Bool.eq_iff_iff.mpr
  simp [NumericInterval.active]

def intervalSnapshotStepCost (U : Nat) : Nat := 2*lessBudget U U+40*U+80

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2700000 in
theorem intervalSnapshotStep_runs (r : NumericInterval) (tail : Word) (tick n U : Nat) (out : Word)
    (idB : r.id ≤ U) (enB : r.enterAt ≤ U) (stB : r.stopAt ≤ U) (tB : tick ≤ U) :
    let b := r.active tick
    ∃ t ≤ intervalSnapshotStepCost U,
      intervalSnapshotStep.Run (twoStores (intervalSnapshotStore (r.word++tail) tick n out) (emptyStore 12))
        t
        (twoStores (intervalSnapshotStore tail tick (n+b.toNat)
          (if b then (scalarRecord (.inr r.id)).reverse++out else out)) (emptyStore 12)) := by
  dsimp only
  let init := intervalSnapshotStore (r.word++tail) tick n out
  let v := loadedInterval init r tail
  let f := decide (tick<r.enterAt)
  let g := decide (r.stopAt<tick)
  let p := put v 6 [f]
  let q := put p 12 [g]
  let b := r.active tick
  let w := if b then addSelected q r.id n out else q
  let next := intervalSnapshotStore tail tick (n+b.toNat)
    (if b then (scalarRecord (.inr r.id)).reverse++out else out)
  have A := readIntervalRecord_runs init r tail rfl rfl rfl rfl
  obtain ⟨a,ha,C⟩ := lessAfter_runs v 1 4 6 tick r.enterAt rfl rfl
  rw [show v 6 = [] from rfl] at C
  obtain ⟨c,hc,E⟩ := lessAfter_runs p 5 1 12 r.stopAt tick rfl rfl
  rw [show p 12 = [] from rfl] at E
  have test : snapshotTest (tops q) = b := snapshotTest_exact q r tick rfl rfl
  have gate : ∃ u ≤ 8*U+9, snapshotGate.Run q u w := by
    cases hh : b
    · have H := Block.test_no (yes:=addSnapshotVertex) (test.trans hh) (Block.skip_run q)
      exact ⟨2,by omega,by simpa only [w,hh,Bool.false_eq_true,if_false] using H⟩
    · have H := Block.test_yes (no:=Block.skip) (test.trans hh)
        (addSnapshotVertex_runs q r.id n out rfl rfl rfl rfl rfl)
      exact ⟨8*r.id+8+1,by omega,by simpa only [w,hh,if_true] using H⟩
  obtain ⟨u,hu,G⟩ := gate
  have cap : ∀ j ∈ snapshotErase, (w j).length ≤ U+1 := by
    intro j hj
    simp only [snapshotErase,List.mem_cons,List.not_mem_nil,or_false] at hj
    have a₁ : w 3 = marks r.id := by
      dsimp only [w]
      split <;> rfl
    have a₂ : w 4 = marks r.enterAt := by
      dsimp only [w]
      split <;> rfl
    have a₃ : w 5 = marks r.stopAt := by
      dsimp only [w]
      split <;> rfl
    have a₄ : w 6 = [f] := by
      dsimp only [w]
      split <;> rfl
    have a₅ : w 12 = [g] := by
      dsimp only [w]
      split <;> rfl
    rcases hj with rfl|rfl|rfl|rfl|rfl
    · rw [a₁,marks_len]; omega
    · rw [a₂,marks_len]; omega
    · rw [a₃,marks_len]; omega
    · rw [a₄]; change 1≤U+1; omega
    · rw [a₅]; change 1≤U+1; omega
  obtain ⟨k,hk,K⟩ := clearFields_runs snapshotErase w (U+1) cap
  have clean : clearedFields w snapshotErase = next := by
    funext j
    cases hh : b <;> fin_cases j <;> simp only [clearedFields, w, next, hh, Bool.toNat,
      Bool.false_eq_true, if_false, if_true] <;> rfl
  rw [clean] at K
  have done := Block.seq_run (lift_first_run (emptyStore 12) A) (Block.seq_run C
    (Block.seq_run E (lift_first_run (emptyStore 12) (Block.seq_run G K))))
  refine ⟨2*(r.id+r.enterAt+r.stopAt)+12+(a+(c+(u+k))),?_,done⟩
  have a' := ha.trans (lessBudget_mono tick r.enterAt U tB enB)
  have c' := hc.trans (lessBudget_mono r.stopAt tick U stB tB)
  change k ≤ (3*(U+1)+1)*5+1 at hk
  unfold intervalSnapshotStepCost
  omega

def intervalSnapshot : Block 26 := Block.loop (nonempty (snapshotLeft 0)) intervalSnapshotStep

def activeIds (xs : List NumericInterval) (t : Nat) : List Nat :=
  (xs.filter fun x => x.active t).map NumericInterval.id

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2500000 in
/-- Consume the true forward interval tape once, collecting exact active
IDs in tape order with a physically charged count register. -/
theorem intervalSnapshot_runs (xs : List NumericInterval) (t n U : Nat) (out : Word)
    (tB : t ≤ U) (fit : ∀ x ∈ xs, x.id ≤ U ∧ x.enterAt ≤ U ∧ x.stopAt ≤ U) :
    ∃ u ≤ (intervalSnapshotStepCost U+1)*xs.length+1,
      intervalSnapshot.Run (twoStores (intervalSnapshotStore (intervalTable xs) t n out) (emptyStore 12)) u
        (twoStores (intervalSnapshotStore [] t (n+(activeIds xs t).length)
          ((vertexRecords (activeIds xs t)).reverse++out)) (emptyStore 12)) := by
  induction xs generalizing n out with
  | nil =>
    have f : nonempty (snapshotLeft 0) (tops (twoStores (intervalSnapshotStore [] t n out) (emptyStore 12))) = false := rfl
    exact ⟨1,by simp,by simpa [intervalTable,activeIds,vertexRecords,scalarStream] using
      (show intervalSnapshot.Run (twoStores (intervalSnapshotStore [] t n out) (emptyStore 12)) 1
        (twoStores (intervalSnapshotStore [] t n out) (emptyStore 12)) from Block.loop_done f)⟩
  | cons r rs ih =>
    let b := r.active t
    let next := if b then (scalarRecord (.inr r.id)).reverse++out else out
    have h := fit r List.mem_cons_self
    obtain ⟨u,hu,A⟩ := intervalSnapshotStep_runs r (intervalTable rs) t n U out h.1 h.2.1 h.2.2 tB
    obtain ⟨v,hv,B⟩ := ih (n+b.toNat) next (fun x hx => fit x (List.mem_cons_of_mem _ hx))
    have on : nonempty (snapshotLeft 0)
      (tops (twoStores (intervalSnapshotStore (intervalTable (r::rs)) t n out) (emptyStore 12))) = true := rfl
    have R := Block.loop_step on A B
    refine ⟨u+v+1,?_,?_⟩
    · rw [List.length_cons,Nat.mul_succ]
      omega
    · cases hh : b
      · simpa only [b,hh,activeIds,List.filter_cons_of_neg,Bool.false_eq_true,not_false_eq_true,
          List.map_cons,Bool.toNat,Nat.add_zero,next,if_false] using R
      · have count : n+b.toNat+(activeIds rs t).length = n+((activeIds rs t).length+1) := by
          rw [hh]
          change n+1+(activeIds rs t).length = n+((activeIds rs t).length+1)
          omega
        rw [count] at R
        simpa only [b,hh,activeIds,List.filter_cons_of_pos,List.map_cons,List.length_cons,
          vertexRecords,scalarStream,List.flatMap_cons,List.reverse_append,List.append_assoc,
          next,if_true] using R

#print axioms intervalSnapshotStep_runs
#print axioms intervalSnapshot_runs
end WidthPaper.ReductionComplete.Normalize
