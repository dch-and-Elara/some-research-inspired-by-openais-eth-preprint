import ScheduleTriangleTableAfter

set_option autoImplicit false

namespace WidthPaper.ReductionComplete.Normalize

open FinalHard.Blocks StackWire ReadTwo CNFTrace CNFCompiler FinalTail

abbrev bagSourceWork (zero : Bool) := crownLogWork zero+20
abbrev bagGuardWork (zero : Bool) := bagSourceWork zero+14+14

private def bagSourceDim (zero : Bool) (j : Bank 18) : Bank (bagSourceWork zero) :=
  nextBanks (crownLogWork zero) 18 j

private def bagSourceBase (zero : Bool) : Bank (bagSourceWork zero) :=
  firstBanks (crownLogWork zero) 18 (crownCountBank zero 3)

private def bagSourceRaw (zero : Bool) (j : Bank (rawRowsWork zero)) : Bank (bagSourceWork zero) :=
  firstBanks (crownLogWork zero) 18 (crownRawBank zero j)

private def inGuards (zero : Bool) (j : Bank (bagSourceWork zero)) : Bank (bagGuardWork zero) :=
  firstBanks (bagSourceWork zero+14) 12 (firstBanks (bagSourceWork zero) 12 j)

private def leftGuardTape (zero : Bool) : Bank (bagGuardWork zero) :=
  firstBanks (bagSourceWork zero+14) 12 (nextBanks (bagSourceWork zero) 12 8)

private def rightGuardTape (zero : Bool) : Bank (bagGuardWork zero) :=
  nextBanks (bagSourceWork zero+14) 12 8

private def guardsBlock (zero : Bool) : Block (bagGuardWork zero) :=
  pairGuardFieldsAfter (bagSourceDim zero 7) (bagSourceDim zero 6) (bagSourceDim zero 11)

private def afterGuards (zero : Bool) : Block (triangleTableAfterWork (bagGuardWork zero)) :=
  triangleTableAfter (inGuards zero (bagSourceBase zero)) (inGuards zero (bagSourceRaw zero (triangleRowsTape zero)))
    (inGuards zero (bagSourceRaw zero (triangleWiresCount zero))) (inGuards zero (bagSourceDim zero 7))
    (leftGuardTape zero) (rightGuardTape zero)

private def guardedDimensionsBlock (zero : Bool) : Block (bagGuardWork zero) :=
  let d := bagSourceWork zero
  let e := bagGuardWork zero
  let mid : Block (d+14) := @liftBlock d (d+14) (firstBanks d 12) (crownDimensionsBlock zero)
  @Block.seq e (@liftBlock (d+14) e (firstBanks (d+14) 12) mid) (guardsBlock zero)

def positiveTriangleTableBlock (zero : Bool) : Block (triangleTableAfterWork (bagGuardWork zero)) :=
  let e := bagGuardWork zero
  let k := triangleTableAfterWork e
  let mid : Block (e+14) := @liftBlock e (e+14) (firstBanks e 12) (guardedDimensionsBlock zero)
  @Block.seq k (@liftBlock (e+14) k (firstBanks (e+14) 100) mid) (afterGuards zero)

def guardSourceBudget (M : Nat) : Nat := 2*((8*M+17)*M+6)

def positiveTriangleTableBudget (L : Nat) (zero : Bool) : Nat :=
  let T := crownDimensionsBudget L zero
  let M := L+T
  let G := guardSourceBudget M
  let S := M+G
  T+G+(68*S+17+triangleTableBudget S)

theorem positiveTriangleTableBudget_poly (zero : Bool) : StepPolynomial (fun L => positiveTriangleTableBudget L zero) := by
  let c := StepPolynomial.constant
  let T := crownDimensionsBudget_poly zero
  let M := StepPolynomial.identity.add T
  let G := (c 2).mul (((((c 8).mul M).add (c 17)).mul M).add (c 6))
  let S := M.add G
  exact (T.add G).add ((((c 68).mul S).add (c 17)).add (triangleTableBudget_poly S))

def positiveTriangleTableBank (zero : Bool) : Bank (triangleTableAfterWork (bagGuardWork zero)) :=
  nextBanks (bagGuardWork zero) 114 (tableControl 8)

def positiveTriangleOld (zero : Bool) : Bank (bagGuardWork zero) ↪ Bank (triangleTableAfterWork (bagGuardWork zero)) :=
  firstBanks (bagGuardWork zero) 114

def positiveTriangleDim (zero : Bool) (j : Bank 18) : Bank (triangleTableAfterWork (bagGuardWork zero)) :=
  positiveTriangleOld zero (inGuards zero (bagSourceDim zero j))

def positiveTriangleBase (zero : Bool) : Bank (triangleTableAfterWork (bagGuardWork zero)) :=
  positiveTriangleOld zero (inGuards zero (bagSourceBase zero))

def positiveTrianglePad (zero : Bool) : Bank (triangleTableAfterWork (bagGuardWork zero)) :=
  let pad := firstBanks (crownLogWork zero) 18
    (firstBanks (crownWork zero) 12 (nextBanks (triangleWork zero) 26 (nextBanks 12 12 8)))
  positiveTriangleOld zero (inGuards zero pad)

def positiveTriangleLeft (zero : Bool) : Bank (triangleTableAfterWork (bagGuardWork zero)) :=
  positiveTriangleOld zero (leftGuardTape zero)

def positiveTriangleRight (zero : Bool) : Bank (triangleTableAfterWork (bagGuardWork zero)) :=
  positiveTriangleOld zero (rightGuardTape zero)

def positiveTriangleEvents (zero : Bool) : Bank (triangleTableAfterWork (bagGuardWork zero)) :=
  nextBanks (bagGuardWork zero) 114 (tableControl 4)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2100000 in
set_option diagnostics true in
/-- The machine computes both guard tapes from the crown offsets and
physically broadcasts them across the complete triangle section, starting
from the original canonical live input. -/
theorem positiveTriangleTableBlock_runs (s : SAT3) (zero : Bool)
    (live : CNFTrace.live (CanonicalTrace.source s)) :
    let p := CanonicalTrace.source s
    let net := Emitter.scheduledNet p zero (Nat.zero_lt_of_lt live.2)
    let w := net.inputs+net.gates.size
    let F := FinalEmitter.scheduledRawRows net
    let base := 3*(w+F.length)
    let padded := base+padCount (base-net.inputs)
    let m := padded-net.inputs
    let len := 3+6*Nat.clog 2 m
    let start := padded+payloadSize zero p.n+m
    let finish := start+len+payloadSize zero (2*m+p.n)
    ∃ t ≤ positiveTriangleTableBudget s.word.length zero,
      ∃ z : Store (triangleTableAfterWork (bagGuardWork zero)),
        (positiveTriangleTableBlock zero).Run ((positiveTriangleTableBlock zero).machine.initial s.word).stack t z ∧
        z (positiveTriangleTableBank zero) =
          (bagTable (broadcast (ids start len++ids finish len) (numericTriangleBags w F))).reverse ∧
        (∀ j : Bank 18, z (positiveTriangleDim zero j) = crownOffsetResult padded m p.n (Nat.clog 2 m) zero j) ∧
        z (positiveTriangleBase zero) = marks base ∧
        z (positiveTrianglePad zero) = marks (padCount (base-net.inputs)) ∧
        z (positiveTriangleLeft zero) = (vertexRecords (ids start len)).reverse ∧
        z (positiveTriangleRight zero) = (vertexRecords (ids finish len)).reverse ∧
        z (positiveTriangleEvents zero) = marks (F.length+w) := by
  dsimp only
  let d := bagSourceWork zero
  let e := bagGuardWork zero
  let g := crownDimensionsBlock zero
  let p := CanonicalTrace.source s
  let pos := Nat.zero_lt_of_lt live.2
  let net := Emitter.scheduledNet p zero pos
  let w := net.inputs+net.gates.size
  let F := FinalEmitter.scheduledRawRows net
  let base := 3*(w+F.length)
  let padded := base+padCount (base-net.inputs)
  let m := padded-net.inputs
  let width := Nat.clog 2 m
  let len := 3+6*width
  let start := padded+payloadSize zero p.n+m
  let finish := start+len+payloadSize zero (2*m+p.n)
  let l := ids start len
  let r := ids finish len
  let T := crownDimensionsBudget s.word.length zero
  let M := s.word.length+T
  let G := guardSourceBudget M
  let S := M+G
  obtain ⟨u,hu,src,A,rows,wires⟩ := crownDimensionsBlock_runs s zero live
  let q : Store d := twoStores (crownBaseStores zero src w net.inputs F) (crownOffsetResult padded m p.n width zero)
  change g.Run (g.machine.initial s.word).stack u q at A
  have dim (j : Bank 18) : q (bagSourceDim zero j) = crownOffsetResult padded m p.n width zero j :=
    twoStores_right .. 
  have keep (j : Bank (rawRowsWork zero)) : q (bagSourceRaw zero j) = src j :=
    (twoStores_left ..).trans ((twoStores_left ..).trans ((twoStores_left ..).trans (twoStores_left ..)))
  have raw : q (bagSourceRaw zero (triangleRowsTape zero)) = (numericCNFWire F).reverse := (keep _).trans rows
  have wire : q (bagSourceRaw zero (triangleWiresCount zero)) = marks w := (keep _).trans wires
  have b : q (bagSourceBase zero) = marks base := by
    simp only [q,bagSourceBase,crownBaseStores,crownCountBank,twoStores_left,twoStores_right]
    rfl
  have cap (j : Bank d) : (q j).length ≤ M := by
    have fit := grow_on_bank A j
    have read : (((g.machine.initial s.word).stack j)).length ≤ s.word.length := by
      change (if j.val = 0 then s.word else []).length ≤ s.word.length
      split
      · exact le_rfl
      · exact Nat.zero_le _
    exact fit.trans (Nat.add_le_add read hu)
  have ncap := cap (bagSourceDim zero 12)
  rw [dim,show crownOffsetResult padded m p.n width zero 12 = marks (finish+len) from rfl,marks_len] at ncap
  obtain ⟨v,hv,B⟩ := @pairGuardFieldsAfter_runs d q (bagSourceDim zero 7) (bagSourceDim zero 6)
    (bagSourceDim zero 11) len start finish M ((dim 7).trans rfl) ((dim 6).trans rfl) ((dim 11).trans rfl)
    (by dsimp only [finish] at ncap; omega) ncap
  let q' : Store e := @twoStores (d+14) 12 (@twoStores d 12 q (guardFieldStore 0 (start+len) (vertexRecords l).reverse))
    (guardFieldStore 0 (finish+len) (vertexRecords r).reverse)
  have keeps (j : Bank d) : q' (inGuards zero j) = q j := (twoStores_left ..).trans (twoStores_left ..)
  have readL : q' (leftGuardTape zero) = (vertexRecords l).reverse := (twoStores_left ..).trans ((twoStores_right ..).trans rfl)
  have readR : q' (rightGuardTape zero) = (vertexRecords r).reverse := (twoStores_right ..).trans rfl
  have lcap := grow_on_bank B (leftGuardTape zero)
  have rcap := grow_on_bank B (rightGuardTape zero)
  change (q' (leftGuardTape zero)).length ≤ 0+v at lcap
  change (q' (rightGuardTape zero)).length ≤ 0+v at rcap
  rw [readL,List.length_reverse,Nat.zero_add] at lcap
  rw [readR,List.length_reverse,Nat.zero_add] at rcap
  have sv := cap (bagSourceBase zero)
  rw [b,marks_len] at sv
  have fit : F.length+w ≤ S := by dsimp only [base] at sv; dsimp only [S]; omega
  have wb := cap (bagSourceRaw zero (triangleRowsTape zero))
  rw [raw,List.length_reverse] at wb
  have bounds : TriangleTableBounds F w S l r := by
    refine ⟨by omega,by omega,?_,?_,?_,?_⟩
    · exact wb.trans (Nat.le_add_right ..)
    · rw [ids_length]; dsimp only [S]; omega
    · exact lcap.trans (hv.trans (Nat.le_add_left ..))
    · exact rcap.trans (hv.trans (Nat.le_add_left ..))
  have ⟨_,short,inside⟩ := triangleSourceBounds s zero pos
  have ends : ∀ row ∈ F, ∀ port ∈ row, port.1 ≤ S :=
    fun row hr port hp => ((inside row hr port hp).le).trans bounds.wires
  obtain ⟨y,hy,C⟩ := @triangleTableAfter_runs e q'
    (inGuards zero (bagSourceBase zero)) (inGuards zero (bagSourceRaw zero (triangleRowsTape zero)))
    (inGuards zero (bagSourceRaw zero (triangleWiresCount zero))) (inGuards zero (bagSourceDim zero 7))
    (leftGuardTape zero) (rightGuardTape zero) F w S l r
    (by rw [keeps,b]; congr 1; omega) ((keeps _).trans raw) ((keeps _).trans wire)
    (by rw [ids_length]; exact (keeps _).trans ((dim 7).trans rfl)) readL readR
    bounds fit short ends (by simp [l,r])
  let blank12 : Store 12 := fun _ => []
  let blank100 : Store 100 := fun _ => []
  let sub : Block (d+14) := @liftBlock d (d+14) (firstBanks d 12) g
  let step : Block e := @liftBlock (d+14) e (firstBanks (d+14) 12) sub
  let blk := guardedDimensionsBlock zero
  have first : step.Run (blk.machine.initial s.word).stack u
      (@twoStores (d+14) 12 (@twoStores d 12 q blank12) blank12) := by
    have x : sub.Run (sub.machine.initial s.word).stack u (@twoStores d 12 q blank12) := by
      have x := @lift_first_run d 12 g _ q u blank12 A
      rw [@twoStores_initial d 12 g sub s.word] at x
      exact x
    have y := @lift_first_run (d+14) 12 sub _ _ u blank12 x
    rw [@twoStores_initial (d+14) 12 sub blk s.word] at y
    exact y
  have guardRun : blk.Run (blk.machine.initial s.word).stack (u+v) q' :=
    Block.seq_run first B
  let mid : Block (e+14) := @liftBlock e (e+14) (firstBanks e 12) blk
  let producer := positiveTriangleTableBlock zero
  have aux := @lift_first_run e 12 blk _ q' (u+v) blank12 guardRun
  rw [@twoStores_initial e 12 blk mid s.word] at aux
  have up := @lift_first_run (e+14) 100 mid _ _ (u+v) blank100 aux
  rw [@twoStores_initial (e+14) 100 mid producer s.word] at up
  have C' : (afterGuards zero).Run
      (@twoStores (e+14) 100 (@twoStores e 12 q' blank12) blank100) y _ := C
  have all := Block.seq_run up C'
  refine ⟨u+v+y,Nat.add_le_add (Nat.add_le_add hu hv) hy,_,all,?_,?_,?_,?_,?_,?_,?_⟩
  · unfold positiveTriangleTableBank
    rw [twoStores_right,twoStores_left]
    change (bagTable (triangleBroadcastBags F w 0 (F.length+w) l r)).reverse = _
    rw [triangleBroadcastBags_exact F w start len finish (by dsimp only [start,padded]; omega)
      (by dsimp only [finish]; omega)]
  · intro j
    unfold positiveTriangleDim positiveTriangleOld
    rw [twoStores_left,keeps,dim]
  · unfold positiveTriangleBase positiveTriangleOld
    rw [twoStores_left,keeps,b]
  · unfold positiveTrianglePad positiveTriangleOld
    rw [twoStores_left,keeps]
    simp only [q,crownBaseStores,crownCountsResult,twoStores_left,twoStores_right]
    rfl
  · unfold positiveTriangleLeft positiveTriangleOld
    rw [twoStores_left,readL]
  · unfold positiveTriangleRight positiveTriangleOld
    rw [twoStores_left,readR]
  · unfold positiveTriangleEvents
    rw [twoStores_right,twoStores_left]
    rfl

#print axioms positiveTriangleTableBudget_poly
#print axioms positiveTriangleTableBlock_runs

end WidthPaper.ReductionComplete.Normalize

