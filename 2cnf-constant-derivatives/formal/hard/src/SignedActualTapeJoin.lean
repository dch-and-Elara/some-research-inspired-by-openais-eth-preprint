import SignedRawTapeStage
import SignedDenseClockJoin
import SignedCompactRemainingMajorants
import SignedCompactRawCeiling

set_option autoImplicit false

namespace WidthPaper.ReductionComplete.Normalize
open FinalHard.Blocks StackWire ReadTwo SignedLift CNFLayout Emitter CopyParity.CNF

namespace ActualTape

def groupCap (u : Nat) :=
  groupOnceCost (CompactMaj.closing u) (CompactMaj.row u) u (CompactMaj.span u)

def edgeCap (u : Nat) :=
  CompactMaj.edge u+writeTapeOrdinalCost (CompactMaj.span u)+2+(3*CompactMaj.span u+1)

def stageCap (u : Nat) :=
  (30*u+11) + (CompactMaj.dimensions u + ((groupCap u+1)*u+1)+((edgeCap u+5)*u+1))

def capOnWord (z : Bool) (g n : Nat) :=
  stageCap (n+rawClauseBudget n z g)

private theorem span_poly : StepPolynomial CompactMaj.span :=
  (StepPolynomial.identity.mul (StepPolynomial.identity.add (StepPolynomial.constant 2))).mul
    (StepPolynomial.identity.add (StepPolynomial.constant 1))

private theorem groupCap_poly : StepPolynomial groupCap := by
  unfold groupCap groupOnceCost
  let c := StepPolynomial.constant
  let p := StepPolynomial.identity
  have copy := ((c 6).mul p).add (c 2)
  have rows := ((((CompactMaj.row_poly.add (c 4)).add (c 5)).mul p)).add (c 1)
  have clear := (((((c 3).mul (p.add span_poly)).add (c 1)).mul (c 2))).add (c 1)
  exact ((((CompactMaj.closing_poly.add copy).add rows).add clear)).add (c 2)

private theorem edgeCap_poly : StepPolynomial edgeCap := by
  unfold edgeCap writeTapeOrdinalCost callBound
  let c := StepPolynomial.constant
  exact ((CompactMaj.edge_poly.add (((c (3*(12+2)+7)).mul (((c 14).mul span_poly).add (c 9))).add
    (c ((12+2)+3)))).add (c 2)).add (((c 3).mul span_poly).add (c 1))

private theorem stageCap_poly : StepPolynomial stageCap := by
  unfold stageCap
  let c := StepPolynomial.constant
  let p := StepPolynomial.identity
  exact (((c 30).mul p).add (c 11)).add
    ((CompactMaj.dimensions_poly.add (((groupCap_poly.add (c 1)).mul p).add (c 1))).add
      (((edgeCap_poly.add (c 5)).mul p).add (c 1)))

theorem capOnWord_poly (z : Bool) (g : Nat) : StepPolynomial (capOnWord z g) :=
  @SignedClockJoin.polynomial_subst stageCap (fun n => n+rawClauseBudget n z g)
    stageCap_poly (CompactMaj.rawInputCeiling_poly z g)

private theorem horizon_le (old : PathInstance) (p : old.ValidPath) {L S U : Nat}
    (bound : CompactMaj.Inputs old p L S U) :
    old.bags.length*((oldSorted old p).length+2)*(old.n*(L+1)+1) ≤ CompactMaj.span U := by
  unfold CompactMaj.span
  exact Nat.mul_le_mul (Nat.mul_le_mul bound.nBags (Nat.add_le_add_right bound.nEdges 2))
    (Nat.add_le_add_right bound.all 1)

private def costWitness (old : PathInstance) (p : old.ValidPath) (unit : old.UnitFree)
    {L S Δ U : Nat} (hS : 2 ≤ S) (fit : ∀ v, degree (oldSorted old p) v ≤ Δ)
    (size : L+1=block S Δ) (bound : CompactMaj.Inputs old p L S U) :
    TapeCostWitness old p unit hS fit size where
  ent := CompactMaj.enter U
  row := CompactMaj.row U
  group := groupCap U
  edge := edgeCap U
  entryBound := fun v q slot j src rv rj =>
    CompactMaj.enter_le q slot old p v j bound src rv rj (deadline_le hS fit size v j)
  rowBound := by
    intro v j
    let H := compactHosts old p unit
    let W := timedWalk hS fit size H
    let r := timedIntervalRow W ⟨v,j⟩
    apply CompactMaj.row_le old p bound j.val (closeTick (L:=L) H v).val (j.isLt.le.trans bound.copies)
      (closeTick (L:=L) H v).isLt.le r
    · exact (numbering old.n L ⟨v,j⟩).isLt.le
    · exact (W.enter v j).isLt.le
    · exact (stop W v j).isLt.le
  groupBound := by
    intro v q src r28 r11
    have hv := v.isLt.le.trans bound.dims
    have vb : (q 11).length ≤ U := by rw [r11,marks_len]; exact hv
    have eb : (q 28).length ≤ U := by simp only [r28,List.length_nil,Nat.zero_le]
    have cl := CompactMaj.closing_le q old p bound src vb eb hv
    have ti := (closeTick (L:=L) (compactHosts old p unit) v).isLt.le.trans (horizon_le old p bound)
    have cp := bound.copies
    change groupOnceCost _ _ (L+1) _ ≤ groupCap U
    unfold groupCap groupOnceCost
    gcongr
  edgeBound := by
    intro q i src r28 r11
    have hi := i.isLt.le.trans bound.nEdges
    have vb : (q 11).length ≤ U := by rw [r11,marks_len]; exact bound.dims
    have eb : (q 28).length ≤ U := by rw [r28,marks_len]; exact hi
    have ed := CompactMaj.edge_le q old p bound src vb eb hi
    have ti := (edgeTick (L:=L) (s:=S) (Δ:=Δ) (compactHosts old p unit) i).isLt.le.trans
      (horizon_le old p bound)
    unfold edgeCap writeTapeOrdinalCost callBound
    gcongr

private theorem pull_le {d U : Nat} (s : Store d) (ports : NativeTapeBanks d)
    (b : ∀ j : Bank d, (s j).length ≤ U) :
    pullPlanTime (nativeTapePlan ports) s ≤ 30*U+11 := by
  have b0 := b ports.bags
  have b1 := b ports.edges
  have b2 := b ports.matching
  have b3 := b ports.copies
  have b4 := b ports.all
  simp only [nativeTapePlan,pullPlanTime,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
  omega



set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
/-- All source field lengths used to instantiate the emitter's time witness
follow from the prior real execution on the raw SAT3 word. Neither
storage bounds nor compact-certificate fields are hypotheses. -/
theorem concreteSeed (z : Bool) (g : Nat) :
    SignedClockJoin.SeedStage z g (rawNativeTapeStage z) (capOnWord z g) := by
  intro s old ck p ne t q _ tim P actual
  let unit := (checkedEmitter_sound ck).2.1
  let U := s.word.length+rawClauseBudget s.word.length z g
  let e := oldSorted old p
  have b : ∀ j : Bank (rawClauseWork z), (q j).length ≤ U := fun j =>
    (@bankLength_from_raw (rawClauseWork z) (rawSignedClauses z g) s.word t q P j).trans
      (Nat.add_le_add_left tim _)
  have ins := CompactMaj.inputs_of_raw s old p unit ne z g t q tim P actual
  let caps : rawNativeWitness old p unit ne g :=
    @costWitness old p unit (SignedClockJoin.clockL old p g) (fixedStride (max 3 g)) (maxDegree e) U
      (fixedStride_min (max 3 g)) (degree_le_max e) (nativeCopiesEquiv old p ne g) ins
  obtain ⟨time,ht,out,R,i,j,k,h⟩ := rawNativeTapeStage_runs z g q old p unit ne U ins.dims
      actual.oldBags actual.sorted actual.matching actual.copies actual.vertices caps
  have d := CompactMaj.dimensions_le (numericBags old) ins.bags ins.edges ins.nEdges ins.all ins.nBags
    ins.dims (le_refl U)
  have pull := pull_le q (rawNativeTapeBanks z) b
  have majG : (caps.group+1)*old.n+1 ≤ (groupCap U+1)*U+1 := by
    change (groupCap U+1)*old.n+1 ≤ (groupCap U+1)*U+1
    exact Nat.add_le_add_right (Nat.mul_le_mul_left (groupCap U+1) ins.dims) 1
  have majE : (caps.edge+5)*e.length+1 ≤ (edgeCap U+5)*U+1 := by
    change (edgeCap U+5)*e.length+1 ≤ (edgeCap U+5)*U+1
    exact Nat.add_le_add_right (Nat.mul_le_mul_left (edgeCap U+5) ins.nEdges) 1
  have upper : time ≤ capOnWord z g s.word.length := ht.trans
    (Nat.add_le_add pull (Nat.add_le_add (Nat.add_le_add d majG) majE))
  refine ⟨time,upper,twoStores q out,R,?_,?_,?_,?_,fun a => twoStores_left ..⟩
  · exact (twoStores_right ..).trans i
  · exact (twoStores_right ..).trans j
  · exact (twoStores_right ..).trans k
  · exact (twoStores_right ..).trans h

def compactBlock (z : Bool) : Block (rawClauseWork z+158) :=
  SignedClockJoin.finish (rawNativeTapeStage z)

def compactClockBound (z : Bool) (g : Nat) : Nat → Nat :=
  SignedClockJoin.stepBound z g (capOnWord z g)

theorem compactClockBound_poly (z : Bool) (g : Nat) : StepPolynomial (compactClockBound z g) :=
  SignedClockJoin.stepBound_poly z g (capOnWord_poly z g)

/-- Exact existing numbered path, not a reordered or just valid substitute.
The accumulator materializes the complete bag table and its length while
retaining all prior fields in the same physical run for either target bit. -/
theorem concreteSignedCompact (z : Bool) (g : Nat) :
    SignedBinary.CompactStage z g 156 (compactBlock z)
      (SignedClockJoin.number (rawClauseWork z)) (SignedClockJoin.table (rawClauseWork z))
      (compactClockBound z g) :=
  SignedClockJoin.compact_of_seed z g _ _ (concreteSeed z g)

#print axioms capOnWord_poly
#print axioms concreteSeed
#print axioms compactClockBound_poly
#print axioms concreteSignedCompact

end ActualTape
end WidthPaper.ReductionComplete.Normalize

