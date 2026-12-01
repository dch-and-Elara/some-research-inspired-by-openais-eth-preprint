import SignedIntervalSnapshot
import SignedHostBagCount

set_option autoImplicit false

namespace WidthPaper.ReductionComplete.Normalize

open FinalHard.Blocks StackWire ReadTwo

private abbrev emitSnap := firstBanks 12 12

def finishIntervalBag : Block 12 :=
  (copyScalarAt 10 11 7 9 (by decide) (by decide) (by decide)).seq (copyForward 8 11 9)

theorem finishIntervalBag_runs (s : Store 12) (vs : List Nat)
    (count : s 10 = marks vs.length) (payload : s 8 = (vertexRecords vs).reverse)
    (h7 : s 7 = []) (h9 : s 9 = []) :
    finishIntervalBag.Run s (8*vs.length+6+(6*(vertexRecords vs).length+2))
      (put s 11 ((bagRecord vs).reverse++s 11)) := by
  let p := put s 11 ((scalarRecord (.inr vs.length)).reverse++s 11)
  have A := copyScalarAt_runs (10 : Bank 12) 11 7 9 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) s vs.length count h7 h9
  have B := copyForward_runs (8 : Bank 12) 11 9 (by decide) (by decide) (by decide) p
    ((put_other _ (by decide) _).trans h9)
  rw [show p 8 = (vertexRecords vs).reverse from (put_other _ (by decide) _).trans payload,
    List.length_reverse,show p 11 = (scalarRecord (.inr vs.length)).reverse++s 11 from put_here ..] at B
  have V : put p 11 ((vertexRecords vs).reverse++((scalarRecord (.inr vs.length)).reverse++s 11)) =
      put s 11 ((bagRecord vs).reverse++s 11) := by
    dsimp only [p]
    rw [put_again]
    simp only [bagRecord,List.reverse_append,List.append_assoc]
  rw [V] at B
  exact Block.seq_run A B

private def loadIntervalBag {d : Nat} (tape t : Bank d) : Block (d+28) :=
  (pullBackward tape (emitSnap 0) (emitSnap 3) (emitSnap 9)).seq (pullBank t (emitSnap 1) (emitSnap 9))

def intervalBagAfter {d : Nat} (tape t dst : Bank d) : Block (d+28) :=
  ((loadIntervalBag tape t).seq
    (liftBlock (nextBanks d 26) (intervalSnapshot.seq (liftBlock emitSnap finishIntervalBag)))).seq
      (extractScratch (k:=26) (emitSnap 11) (emitSnap 9) dst)

private theorem loadIntervalBag_runs {d : Nat} (s : Store d) (tape t : Bank d) (w : Word)
    (τ : Nat) (raw : s tape = w.reverse) (event : s t = marks τ) :
    (loadIntervalBag tape t).Run (twoStores s (emptyStore 26)) (9*w.length+3+(6*τ+2))
      (twoStores s (twoStores (intervalSnapshotStore w τ 0 []) (emptyStore 12))) := by
  have A := pullBackward_runs tape (emitSnap 0) (emitSnap 3) (emitSnap 9)
    (by decide) (by decide) s (emptyStore 26) rfl rfl
  rw [raw,List.length_reverse,List.reverse_reverse,show emptyStore 26 (emitSnap 0) = [] from rfl,List.append_nil] at A
  let p := put (emptyStore 26) (emitSnap 0) w
  have B := pullBank_runs t (emitSnap 1) (emitSnap 9) (by decide) s p rfl
  have shape : put p (emitSnap 1) (marks τ) =
      twoStores (intervalSnapshotStore w τ 0 []) (emptyStore 12) := by
    funext i; fin_cases i <;> rfl
  rw [event,marks_len,show p (emitSnap 1)=[] from rfl,List.append_nil,shape] at B
  exact Block.seq_run A B

def intervalBagBudget (bytes tick U total active payload : Nat) : Nat :=
  91*(9*bytes+3+(6*tick+2)+((intervalSnapshotStepCost U+1)*total+1)+
    (8*active+6+(6*payload+2)))+31

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2400000 in
/-- Obtain an exact bag record from the actual interval table in the same
clocked run; the inside scan counts and writes the actual selected IDs and
the outside keeps all caller banks besides the requested output. -/
theorem intervalBagAfter_runs {d : Nat} (s : Store d) (tape t dst : Bank d)
    (xs : List NumericInterval) (τ U : Nat)
    (raw : s tape = (intervalTable xs).reverse) (event : s t = marks τ)
    (tB : τ ≤ U) (fit : ∀ x ∈ xs, x.id ≤ U ∧ x.enterAt ≤ U ∧ x.stopAt ≤ U) :
    let ids := activeIds xs τ
    ∃ u ≤ intervalBagBudget (intervalTable xs).length τ U xs.length ids.length (vertexRecords ids).length,
      (intervalBagAfter tape t dst).Run (twoStores s (emptyStore 26)) u
        (twoStores (put s dst ((bagRecord ids).reverse++s dst)) (emptyStore 26)) := by
  dsimp only
  let w := intervalTable xs
  let ids := activeIds xs τ
  have A := loadIntervalBag_runs s tape t w τ raw event
  obtain ⟨v,hv,B⟩ := intervalSnapshot_runs xs τ 0 U [] tB fit
  rw [Nat.zero_add,List.append_nil] at B
  let p := intervalSnapshotStore [] τ ids.length (vertexRecords ids).reverse
  have C := finishIntervalBag_runs p ids rfl rfl rfl rfl
  rw [show p 11=[] from rfl,List.append_nil] at C
  let q := twoStores (put p 11 (bagRecord ids).reverse) (emptyStore 12)
  have ABC := Block.seq_run A (lift_next_run s (Block.seq_run B (lift_first_run (emptyStore 12) C)))
  let t₀ := 9*w.length+3+(6*τ+2)+
    (v+(8*ids.length+6+(6*(vertexRecords ids).length+2)))
  let K := 9*w.length+3+(6*τ+2)+((intervalSnapshotStepCost U+1)*xs.length+1)+
    (8*ids.length+6+(6*(vertexRecords ids).length+2))
  have endBound : t₀ ≤ K := by dsimp only [t₀,K]; omega
  have bound : boundedStore q K := fun j => (right_growth ABC j).trans endBound
  have clean : q (emitSnap 9) = [] := (twoStores_left ..).trans rfl
  have result : q (emitSnap 11) = (bagRecord ids).reverse := (twoStores_left ..).trans (put_here ..)
  obtain ⟨u,hu,F⟩ := extractScratch_runs (emitSnap 11) (emitSnap 9) dst (by decide) s q clean K bound
  rw [result] at F
  exact ⟨t₀+u,by change _ ≤ 91*K+31; omega,Block.seq_run ABC F⟩

#print axioms finishIntervalBag_runs
#print axioms intervalBagAfter_runs
end WidthPaper.ReductionComplete.Normalize
