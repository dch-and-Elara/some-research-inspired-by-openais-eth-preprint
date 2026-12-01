import ScheduleCrownTapeSource
import ScheduleInnerCrownAfter
import ScheduleCrownSuffix

set_option autoImplicit false

namespace WidthPaper.ReductionComplete.Normalize

open FinalHard.Blocks StackWire ReadTwo CNFTrace CNFCompiler FinalTail

private theorem bitRectBudgetMono (M : Nat) {a b : Nat} (h : a ≤ b) :
    bitRectangleBudget M a ≤ bitRectangleBudget M b := by
  simp only [bitRectangleBudget]
  omega

private theorem rectStepBudgetMono (M : Nat) {a b : Nat} (h : a ≤ b) :
    rectLoopStepBudget M a ≤ rectLoopStepBudget M b := by
  have v := bitRectBudgetMono M h
  simp only [rectLoopStepBudget,Nat.add_mul,Nat.mul_add]
  omega

theorem innerCrownBudget_mono (M : Nat) {a b c d : Nat} (bits : a ≤ b) (len : c ≤ d) :
    innerCrownBudget M a c ≤ innerCrownBudget M b d := by
  have h := bitRectBudgetMono M len
  have r := Nat.mul_le_mul_right (bitRectangleBudget M 0) (Nat.mul_le_mul_left 2 bits)
  have L := Nat.add_le_add h r
  have t := rectStepBudgetMono M L
  have prod := Nat.mul_le_mul (Nat.add_le_add_right (Nat.mul_le_mul_left 2 t) 5) bits
  simp only [innerCrownBudget]
  omega

theorem crownSuffixBudget_mono (M : Nat) {a b : Nat} (h : a ≤ b) :
    crownSuffixBudget M a ≤ crownSuffixBudget M b := by
  simp only [crownSuffixBudget]
  omega

private theorem bitBudgetPoly {f g : Nat → Nat} (m : StepPolynomial f) (len : StepPolynomial g) :
    StepPolynomial (fun L => bitRectangleBudget (f L) (g L)) := by
  let c := StepPolynomial.constant
  let tape := (((c 2).mul m).add (c 1)).mul m
  let rate := (((((c 11).mul m).add (c 11)).mul m).add ((c 32).mul m)).add (c 23)
  let head := (((((c 30).mul tape).add ((c 36).mul m)).add (c 45)).add
    (rate.mul (m.add m))).add ((c 18).mul len)
  let core := (c 13).mul (((((c 24).mul m).add (c 33)).mul (c 2)).add (c 1))
  let links := (c 8).mul (((((c 29).mul m).add (c 31)).mul m).add (c 1))
  exact (head.add core).add links

private theorem loopStepPoly {f g : Nat → Nat} (m : StepPolynomial f) (len : StepPolynomial g) :
    StepPolynomial (fun L => rectLoopStepBudget (f L) (g L)) := by
  let c := StepPolynomial.constant
  let R := bitBudgetPoly m len
  let G := bitBudgetPoly m (c 0)
  let clear := ((c 3).mul R).add (c 1)
  let head := ((R.add ((c 3).mul len)).add ((c 6).mul (G.add len))).add (c 3)
  let a := (head.add (clear.mul (c 42))).add (c 1)
  exact ((a.add (clear.mul (c 60))).add (c 1)).add (c 7)

private theorem innerBudgetPoly {f g h : Nat → Nat} (m : StepPolynomial f) (bits : StepPolynomial g)
    (len : StepPolynomial h) : StepPolynomial (fun L => innerCrownBudget (f L) (g L) (h L)) := by
  let c := StepPolynomial.constant
  let U := bitBudgetPoly m len
  let L := U.add (((c 2).mul bits).mul (bitBudgetPoly m (c 0)))
  let R := ((((c 2).mul (loopStepPoly m L)).add (c 5)).mul bits)
  let tape := (((c 2).mul m).add (c 1)).mul m
  exact (((((U.add R).add (c 1)).add ((c 6).mul ((m.add m).add U))).add ((c 18).mul tape))).add (c 20)

private theorem suffixBudgetPoly {f g : Nat → Nat} (m : StepPolynomial f) (len : StepPolynomial g) :
    StepPolynomial (fun L => crownSuffixBudget (f L) (g L)) := by
  let c := StepPolynomial.constant
  let P := ((((((c 24).mul m).add (c 33)).mul m).add ((c 18).mul m)).add ((c 6).mul len)).add (c 13)
  let O := ((((((c 28).mul m).add (c 75)).mul m).add (c 12)).mul m).add ((c 24).mul m)
  exact P.add ((O.add ((c 6).mul P)).add (c 11))

open private WidthPaper.ReductionComplete.Normalize.endpointWire from ScheduleRectangleEdges

private abbrev tape := WidthPaper.ReductionComplete.Normalize.endpointWire
private abbrev tapeWork (zero : Bool) := crownTapeSourceWork zero
private abbrev innerWork (zero : Bool) := tapeWork zero+42+116
abbrev positiveEdgeWork (zero : Bool) := innerWork zero+14+18

private def tapeDim (zero : Bool) (j : Bank 18) : Bank (tapeWork zero) :=
  crownTapeOriginal (prefixDimensionBank zero j)

private def startsInner (zero : Bool) : Block (innerWork zero) :=
  innerCrownAfter (tapeDim zero 6) (tapeDim zero 3) (crownMarkerTape (crownPrefixWork zero))
    (crownHelperTape (crownPrefixWork zero)) (crownPublicTape (crownPrefixWork zero))
    (crownTapeOriginal (prefixEdgesBank zero))

private def innerField (zero : Bool) (j : Bank 18) : Bank (innerWork zero) :=
  firstBanks (tapeWork zero+42) 114 (firstBanks (tapeWork zero) 40 (tapeDim zero j))

private def innerEdges (zero : Bool) : Bank (innerWork zero) :=
  nextBanks (tapeWork zero+42) 114 (rectLoopBank 8)

private def positiveEdgeBank (zero : Bool) : Bank (positiveEdgeWork zero) :=
  nextBanks (innerWork zero+14) 16 ((firstBanks 12 2) 8)

def positiveRetainedField (zero : Bool) (j : Bank 18) : Bank (positiveEdgeWork zero) :=
  firstBanks (innerWork zero+14) 16 (firstBanks (innerWork zero) 12 (innerField zero j))

set_option maxHeartbeats 1200000 in
def positiveEdgeSourceBlock (zero : Bool) : Block (positiveEdgeWork zero) :=
  let k := tapeWork zero
  let d := innerWork zero
  let f : Block (k+42) := @liftBlock k (k+42) (firstBanks k 40) (crownTapeSourceBlock zero)
  let g : Block d := @liftBlock (k+42) d (firstBanks (k+42) 114) f
  let afterInner := @Block.seq d g (startsInner zero)
  let withPayload : Block (d+14) := @liftBlock d (d+14) (firstBanks d 12) afterInner
  @Block.seq (d+14+18)
    (@liftBlock (d+14) (d+14+18) (firstBanks (d+14) 16) withPayload)
    (appendCrownSuffix (innerField zero 10) (innerField zero 9) (innerField zero 6)
      (innerField zero 11) (innerField zero 7) (innerEdges zero))

def positiveEdgeBudget (L : Nat) (zero : Bool) : Nat :=
  let T := crownTapeSourceBudget L zero
  let M := L+T
  let U := innerCrownBudget M M M
  T+U+crownSuffixBudget M U

theorem positiveEdgeBudget_poly (zero : Bool) : StepPolynomial (fun L => positiveEdgeBudget L zero) := by
  let T := crownTapeSourceBudget_poly zero
  let M := StepPolynomial.identity.add T
  let U := innerBudgetPoly M M M
  exact (T.add U).add (suffixBudgetPoly M U)

def positiveEdgeWord (w inputs n : Nat) (F : Emitter.RawCNF) (zero : Bool) : Word :=
  let base := 3*(w+F.length)
  let a := base+padCount (base-inputs)
  let p := payloadSize zero n
  let m := a-inputs
  let bits := Nat.clog 2 m
  let start := a+p+m
  let r := 3+6*bits
  let second := start+r
  let p' := payloadSize zero (2*m+n)
  let top := second+p'
  let rs := innerCrownPairs (ids (a+p) m) (helperIds a inputs) (publicIds inputs++ids a p) bits
  (positivePrefixEdges w inputs n F zero).reverse++rectStream start rs++
    pathEdgeWire second p'++outerEdgeWire start top r

private theorem idsBounds (a n : Nat) : (ids a n).length = n ∧ (∀ v ∈ ids a n, v < a+n) := by
  constructor
  · simp [ids]
  · intro v h
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp h
    have e := List.mem_range.mp hi
    omega

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
/-- One nondegenerate run on the original binary SAT word writes all
raw positive edge sections, through the complete second crown. The
edge accumulator contains the reverse of the pre-normalization order. -/
theorem positiveEdgeSourceBlock_runs (s : SAT3) (zero : Bool) (live : CNFTrace.live (CanonicalTrace.source s)) :
    let net := Emitter.scheduledNet (CanonicalTrace.source s) zero (Nat.zero_lt_of_lt live.2)
    let w := net.inputs+net.gates.size
    let F := FinalEmitter.scheduledRawRows net
    let n := (CanonicalTrace.source s).n
    let base := 3*(w+F.length)
    let a := base+padCount (base-net.inputs)
    let m := a-net.inputs
    ∃ t ≤ positiveEdgeBudget s.word.length zero, ∃ q : Store (positiveEdgeWork zero),
      (positiveEdgeSourceBlock zero).Run ((positiveEdgeSourceBlock zero).machine.initial s.word).stack t q ∧
      q (positiveEdgeBank zero) = (positiveEdgeWord w net.inputs n F zero).reverse ∧
      ∀ j : Bank 18, q (positiveRetainedField zero j) = crownOffsetResult a m n (Nat.clog 2 m) zero j := by
  dsimp only
  let net := Emitter.scheduledNet (CanonicalTrace.source s) zero (Nat.zero_lt_of_lt live.2)
  let w := net.inputs+net.gates.size
  let F := FinalEmitter.scheduledRawRows net
  let n := (CanonicalTrace.source s).n
  let i := net.inputs
  let base := 3*(w+F.length)
  let padded := base+padCount (base-i)
  let p := payloadSize zero n
  let m := padded-i
  let bits := Nat.clog 2 m
  let start := padded+p+m
  let r := 3+6*bits
  let second := start+r
  let p' := payloadSize zero (2*m+n)
  let top := second+p'
  let T := crownTapeSourceBudget s.word.length zero
  let M := s.word.length+T
  let U := innerCrownBudget M M M
  let ms := ids (padded+p) m
  let hs := helperIds padded i
  let ps := publicIds i++ids padded p
  let rs := innerCrownPairs ms hs ps bits
  let pre := positivePrefixEdges w i n F zero
  let joined := (rectStream start rs).reverse++pre
  obtain ⟨u,hu,source,A,rows,wires⟩ := crownTapeSourceBlock_runs s zero live
  let src := crownPrefixStore zero source w i n F
  let q := crownTapesResult src i padded p (padded+p) m
  have dimensionRead (j : Bank 18) : q (tapeDim zero j) = crownOffsetResult padded m n bits zero j :=
    (crownTapesOriginal_exact src i padded p (padded+p) m (prefixDimensionBank zero j)).trans
      (crownPrefixDim_exact zero source w i n F j)
  have field (j : Bank 18) (v : Nat) (h : crownOffsetResult padded m n bits zero j = marks v) :
      q (tapeDim zero j) = marks v := (dimensionRead j).trans h
  have baseRead : q (crownTapeOriginal (prefixEdgesBank zero)) = pre :=
    (crownTapesOriginal_exact src i padded p (padded+p) m (prefixEdgesBank zero)).trans
      (crownPrefixEdge_exact zero source w i n F)
  have bound (j : Bank (tapeWork zero)) : (q j).length ≤ M := by
    have g := grow_on_bank A j
    have le : (((crownTapeSourceBlock zero).machine.initial s.word).stack j).length ≤ s.word.length := by
      change (if j.val = 0 then s.word else []).length ≤ s.word.length
      split
      · exact le_rfl
      · exact Nat.zero_le _
    exact g.trans (Nat.add_le_add le hu)
  have hi : i ≤ w := Nat.le_add_right _ _
  have tri : 3*i ≤ padded := by dsimp only [padded,base]; omega
  obtain ⟨mt,ht,pt⟩ := crownTapes_exact src i padded p (padded+p) m
  have topCap : top+r ≤ M := by
    have h := bound (tapeDim zero 12)
    rw [field 12 (top+r) rfl,marks_len] at h
    exact h
  have bitCap : bits ≤ M := by
    have h := bound (tapeDim zero 3)
    rw [field 3 bits rfl,marks_len] at h
    exact h
  have size : start+3+6*bits ≤ M := by dsimp only [top,second,r] at topCap; omega
  have preCap := bound (crownTapeOriginal (prefixEdgesBank zero))
  rw [baseRead] at preCap
  have mCap : m ≤ M := by dsimp only [start] at size; omega
  have hLen : hs.length = m := helperIds_length tri
  have pLen : ps.length = i+p := by simp [ps,publicIds,(idsBounds padded p).1]
  have pCap : ps.length ≤ M := by rw [pLen]; dsimp only [start] at size; omega
  have mv : ∀ v ∈ ms, v ≤ start := fun v hv => Nat.le_of_lt ((idsBounds (padded+p) m).2 v hv)
  have hv : ∀ v ∈ hs, v ≤ start := by
    intro v hm
    have e := List.mem_range.mp (List.mem_filter.mp hm).1
    dsimp only [start]
    omega
  have pv : ∀ v ∈ ps, v ≤ start := by
    intro v hm
    rcases List.mem_append.mp hm with h | h
    · have le := publicIds_mem h
      dsimp only [start]
      omega
    · have le := (idsBounds padded p).2 v h
      dsimp only [start]
      omega
  obtain ⟨v,hv',extra,B⟩ := innerCrownAfter_runs q (tapeDim zero 6) (tapeDim zero 3)
    (crownMarkerTape (crownPrefixWork zero)) (crownHelperTape (crownPrefixWork zero))
    (crownPublicTape (crownPrefixWork zero)) (crownTapeOriginal (prefixEdgesBank zero))
    start bits M ms hs ps pre (field 6 start rfl) (field 3 bits rfl) mt ht pt baseRead
    size bitCap (by rw [show ms.length = m from (idsBounds (padded+p) m).1]; exact mCap) (by rw [hLen]; exact mCap) pCap mv hv pv
  let afterInner := rectLoopFrame (rectLoopStore 0 (start+3+6*bits) bits ms hs joined)
  let k := tapeWork zero
  let a := @twoStores (k+42) 114 (@twoStores k 40 q extra) afterInner
  have keeps (j : Bank 18) : a (innerField zero j) = q (tapeDim zero j) :=
    (twoStores_left _ _ _).trans (twoStores_left _ _ _)
  have take : a (innerEdges zero) = joined :=
    (twoStores_right _ _ _).trans ((twoStores_left _ _ _).trans ((twoStores_left _ _ _).trans rfl))
  have joinedLen := grow_on_bank B (innerEdges zero)
  have scratch : (@twoStores (k+42) 114 (@twoStores k 40 q (fun _ => [])) (fun _ => []))
      (innerEdges zero) = [] := (twoStores_right _ _ _).trans rfl
  change (a (innerEdges zero)).length ≤
    ((@twoStores (k+42) 114 (@twoStores k 40 q (fun _ => [])) (fun _ => [])) (innerEdges zero)).length+v
    at joinedLen
  rw [take,scratch,List.length_nil,Nat.zero_add] at joinedLen
  have vcap : v ≤ U := hv'.trans (innerCrownBudget_mono M bitCap preCap)
  obtain ⟨x,hx,C⟩ := appendCrownSuffix_runs a (innerField zero 10) (innerField zero 9) (innerField zero 6)
    (innerField zero 11) (innerField zero 7) (innerEdges zero)
    second p' start top r M joined ((keeps 10).trans (field 10 second rfl))
    ((keeps 9).trans (field 9 p' rfl)) ((keeps 6).trans (field 6 start rfl))
    ((keeps 11).trans (field 11 top rfl)) ((keeps 7).trans (field 7 r rfl)) take
    (by change top ≤ M; omega) (max_le_iff.mpr ⟨topCap,by dsimp only [top,second] at topCap; omega⟩)
  let d := innerWork zero
  let blank40 : Store 40 := fun _ => []
  let blank114 : Store 114 := fun _ => []
  let front := liftBlock (firstBanks k 40) (crownTapeSourceBlock zero)
  let midBlock := (liftBlock (firstBanks (k+42) 114) front).seq (startsInner zero)
  have initial1 := lift_first_run blank40 A
  rw [@twoStores_initial k 40 (crownTapeSourceBlock zero) front s.word] at initial1
  have initial2 := lift_first_run blank114 initial1
  rw [@twoStores_initial (k+42) 114 front midBlock s.word] at initial2
  have up := Block.seq_run initial2 B
  let blank12 : Store 12 := fun _ => []
  let blank16 : Store 16 := fun _ => []
  let mid' := liftBlock (firstBanks d 12) midBlock
  have lifted := lift_first_run blank12 up
  rw [@twoStores_initial d 12 midBlock mid' s.word] at lifted
  have lifted' := lift_first_run blank16 lifted
  rw [@twoStores_initial (d+14) 16 mid' (positiveEdgeSourceBlock zero) s.word] at lifted'
  have all := Block.seq_run lifted' C
  have tcap := hx.trans (crownSuffixBudget_mono M (joinedLen.trans vcap))
  refine ⟨u+v+x,?_,_,all,?_,?_⟩
  · change u+v+x ≤ T+U+crownSuffixBudget M U
    omega
  · rw [show positiveEdgeBank zero = nextBanks (d+14) 16 (firstBanks 12 2 8) from rfl,
      twoStores_right]
    change (outerEdgeWire start top r).reverse++(pathEdgeWire second p').reverse++joined =
      (positiveEdgeWord w i n F zero).reverse
    simp only [positiveEdgeWord,List.reverse_append,List.reverse_reverse,List.append_assoc]
    rfl
  · intro j
    exact (twoStores_left _ _ _).trans ((twoStores_left _ _ _).trans ((keeps j).trans (dimensionRead j)))

#print axioms positiveEdgeBudget_poly
#print axioms positiveEdgeSourceBlock_runs

end WidthPaper.ReductionComplete.Normalize
