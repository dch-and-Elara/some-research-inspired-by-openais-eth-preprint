import ScheduleCrownJoin
import ScheduleCrownPathAppend

set_option autoImplicit false

namespace WidthPaper.ReductionComplete.Normalize

open FinalHard.Blocks StackWire ReadTwo CNFTrace CNFCompiler FinalTail

private abbrev sourceWork (zero : Bool) := crownLogWork zero+20
private abbrev crownGroup (zero : Bool) := firstBanks (crownLogWork zero) 18
private abbrev offsetGroup (zero : Bool) := nextBanks (crownLogWork zero) 18

def joinedDimensionBank (zero : Bool) (j : Bank 18) : Bank (joinedCrownWork zero) :=
  firstBanks (sourceWork zero) 0 (offsetGroup zero j)

def joinedBaseBank (zero : Bool) : Bank (joinedCrownWork zero) :=
  firstBanks (sourceWork zero) 0 (crownGroup zero (crownCountBank zero 3))

def joinedPaddingBank (zero : Bool) : Bank (joinedCrownWork zero) :=
  firstBanks (sourceWork zero) 0 (crownGroup zero
    (firstBanks (crownWork zero) 12 (nextBanks (triangleWork zero) 26 (nextBanks 12 12 8))))

def joinedWireBank (zero : Bool) : Bank (joinedCrownWork zero) :=
  nextBanks (sourceWork zero) 0 0

private def appendCost (M bits : Nat) : Nat := (24*M+33)*M+18*M+6*bits+13

private def crownPaddingPathBlock (zero : Bool) : Block (joinedCrownWork zero+14) :=
  appendPathEdges (joinedBaseBank zero) (joinedPaddingBank zero) (joinedWireBank zero)

private def crownPayloadPathBlock (zero : Bool) : Block (joinedCrownWork zero+14+14) :=
  let l := firstBanks (joinedCrownWork zero) 12
  appendPathEdges (l (joinedDimensionBank zero 0)) (l (joinedDimensionBank zero 4))
    (nextBanks (joinedCrownWork zero) 12 8)

private def crownPrefixFirst (zero : Bool) : Block (joinedCrownWork zero+14) :=
  let d := joinedCrownWork zero
  @Block.seq (d+14) (liftBlock (firstBanks d 12) (crownJoinedBlock zero)) (crownPaddingPathBlock zero)

def crownPrefixBlock (zero : Bool) : Block (joinedCrownWork zero+14+14) :=
  let d := joinedCrownWork zero
  @Block.seq (d+14+14) (liftBlock (firstBanks (d+14) 12) (crownPrefixFirst zero))
    (crownPayloadPathBlock zero)

def crownPrefixBudget (L : Nat) (zero : Bool) : Nat :=
  let T := crownJoinedBudget L zero
  let S := L+T
  T+appendCost (2*S) S+appendCost (2*S) (S+appendCost (2*S) S)

theorem crownPrefixBudget_poly (zero : Bool) : StepPolynomial (fun L => crownPrefixBudget L zero) := by
  let c := StepPolynomial.constant
  let T := crownJoinedBudget_poly zero
  let S := StepPolynomial.identity.add T
  let M := (c 2).mul S
  have ap {W : Nat → Nat} (w : StepPolynomial W) :
      StepPolynomial (fun L => appendCost (2*(L+crownJoinedBudget L zero)) (W L)) :=
    (((((c 24).mul M).add (c 33)).mul M).add ((c 18).mul M)).add
      ((c 6).mul w) |>.add (c 13)
  exact (T.add (ap S)).add (ap (S.add (ap S)))

private theorem fromInputBound {k : Nat} {B : Block k} {w : Word} {t : Nat} {s : Store k}
    (run : B.Run (B.machine.initial w).stack t s) : boundedStore s (w.length+t) := by
  intro j
  have h : ((B.machine.initial w).stack j).length ≤ w.length := by
    change (if j.val = 0 then w else []).length ≤ w.length
    split
    · exact le_rfl
    · exact Nat.zero_le _
  exact (grow_on_bank run j).trans (Nat.add_le_add_right h t)

private theorem dimBankLength {k : Nat} (s : Store k) (M : Nat) (h : boundedStore s M)
    (j : Bank k) (n : Nat) (read : s j = marks n) : n ≤ M := by
  simpa only [read,marks_len] using h j

def positivePrefixEdges (w inputs b : Nat) (F : Emitter.RawCNF) (zero : Bool) : Word :=
  let a := 3*(w+F.length)
  let pad := padCount (a-inputs)
  let p := payloadSize zero b
  (pathEdgeWire (a+pad) p).reverse++((pathEdgeWire a pad).reverse++
    (numericCNFWire (numericTriangleEdges w F)).reverse)

def crownPrefixStore (zero : Bool) (source : Store (rawRowsWork zero))
    (w inputs n : Nat) (F : Emitter.RawCNF) : Store (joinedCrownWork zero+14+14) :=
  let a := 3*(w+F.length)
  let pad := padCount (a-inputs)
  let padded := a+pad
  let m := padded-inputs
  let p := payloadSize zero n
  let raw := (numericCNFWire (numericTriangleEdges w F)).reverse
  let mid := (pathEdgeWire a pad).reverse++raw
  let q := @twoStores (crownLogWork zero) 18 (crownBaseStores zero source w inputs F)
    (crownOffsetResult padded m n (Nat.clog 2 m) zero)
  let s : Store (joinedCrownWork zero) := @twoStores (crownLogWork zero+20) 0 q (joinedEdgeStore raw)
  @twoStores (joinedCrownWork zero+14) 12
    (@twoStores (joinedCrownWork zero) 12 s (payloadStore 0 (a+(pad-1)) mid))
    (payloadStore 0 (padded+(p-1)) (positivePrefixEdges w inputs n F zero))

set_option maxHeartbeats 3500000 in
/-- The original nondegenerate input writes both triangle edge sections,
the padding edges and the first payload edges, retaining all crown
dimension registers and the truth rows. -/
theorem crownPrefixBlock_runs (s : SAT3) (zero : Bool) (live : CNFTrace.live (CanonicalTrace.source s)) :
    let net := Emitter.scheduledNet (CanonicalTrace.source s) zero (Nat.zero_lt_of_lt live.2)
    let w := net.inputs+net.gates.size
    let F := FinalEmitter.scheduledRawRows net
    let n := (CanonicalTrace.source s).n
    ∃ t ≤ crownPrefixBudget s.word.length zero, ∃ source : Store (rawRowsWork zero),
      (crownPrefixBlock zero).Run ((crownPrefixBlock zero).machine.initial s.word).stack t
        (crownPrefixStore zero source w net.inputs n F) ∧
      source (triangleRowsTape zero) = (numericCNFWire F).reverse ∧
      source (triangleWiresCount zero) = marks w := by
  dsimp only
  unfold crownPrefixStore positivePrefixEdges
  let net := Emitter.scheduledNet (CanonicalTrace.source s) zero (Nat.zero_lt_of_lt live.2)
  let w := net.inputs+net.gates.size
  let F := FinalEmitter.scheduledRawRows net
  let a := 3*(w+F.length)
  let pad := padCount (a-net.inputs)
  let n := (CanonicalTrace.source s).n
  let m := a+pad-net.inputs
  let p := payloadSize zero n
  let T := crownJoinedBudget s.word.length zero
  let S := s.word.length+T
  let raw := numericCNFWire (numericTriangleEdges w F)
  let mid := (pathEdgeWire a pad).reverse++raw.reverse
  obtain ⟨u,hu,source,A,rows,wires⟩ := crownJoinedBlock_runs s zero live
  let q : Store (sourceWork zero) := @twoStores (crownLogWork zero) 18
    (crownBaseStores zero source w net.inputs F)
    (crownOffsetResult (a+pad) m n (Nat.clog 2 m) zero)
  let base : Store (joinedCrownWork zero) := @twoStores (sourceWork zero) 0 q (joinedEdgeStore raw.reverse)
  have box : boundedStore base S :=
    fun j => (fromInputBound A j).trans (Nat.add_le_add_left hu _)
  have ea : base (joinedBaseBank zero) = marks a := by
    simp only [base,q,joinedBaseBank,crownGroup,crownCountBank,crownBaseStores,twoStores_left,twoStores_right]
    rfl
  have ed : base (joinedPaddingBank zero) = marks pad := by
    simp only [base,q,joinedPaddingBank,crownGroup,crownBaseStores,twoStores_left,twoStores_right]
    rfl
  have ew : base (joinedWireBank zero) = raw.reverse := (twoStores_right _ _ _).trans rfl
  have ep : base (joinedDimensionBank zero 0) = marks (a+pad) :=
    (twoStores_left _ _ _).trans ((twoStores_right _ _ _).trans rfl)
  have ec : base (joinedDimensionBank zero 4) = marks p :=
    (twoStores_left _ _ _).trans ((twoStores_right _ _ _).trans rfl)
  have ba := dimBankLength base S box _ a ea
  have bd := dimBankLength base S box _ pad ed
  have bp := dimBankLength base S box _ (a+pad) ep
  have bc := dimBankLength base S box _ p ec
  have bw : raw.reverse.length ≤ S := ew ▸ box (joinedWireBank zero)
  obtain ⟨v,hv,B⟩ := appendPathEdges_runs base (joinedBaseBank zero) (joinedPaddingBank zero)
    (joinedWireBank zero) a pad (2*S) raw.reverse ea ed ew (by omega)
  let after := payloadStore 0 (a+(pad-1)) mid
  let l := firstBanks (joinedCrownWork zero) 12
  let r := nextBanks (joinedCrownWork zero) 12
  have D : (crownPaddingPathBlock zero).Run (@twoStores (joinedCrownWork zero) 12 base (fun _ : Bank 12 => [])) v
      (@twoStores (joinedCrownWork zero) 12 base after) := B
  obtain ⟨k,hk,E⟩ := appendPathEdges_runs (@twoStores (joinedCrownWork zero) 12 base after)
    (l (joinedDimensionBank zero 0)) (l (joinedDimensionBank zero 4)) (r 8)
    (a+pad) p (2*S) mid ((twoStores_left _ _ _).trans ep)
    ((twoStores_left _ _ _).trans ec) ((twoStores_right _ _ _).trans rfl) (by omega)
  let blank : Store 12 := fun _ => []
  let first := crownPrefixFirst zero
  have firstRun := lift_first_run blank A
  rw [twoStores_initial (b:=12) (crownJoinedBlock zero) first s.word] at firstRun
  have left := lift_first_run blank (Block.seq_run firstRun D)
  rw [twoStores_initial (b:=12) first (crownPrefixBlock zero) s.word] at left
  have mLen : mid.length ≤ v := by
    have g := grow_on_bank D (r 8)
    simpa only [r,twoStores_right,List.length_nil,Nat.zero_add,show after 8 = mid from rfl] using g
  refine ⟨u+v+k,?_,source,Block.seq_run left E,rows,wires⟩
  change v ≤ appendCost (2*S) raw.reverse.length at hv
  change k ≤ appendCost (2*S) mid.length at hk
  change u+v+k ≤ T+appendCost (2*S) S+appendCost (2*S) (S+appendCost (2*S) S)
  dsimp only [appendCost] at *
  omega

#print axioms crownPrefixBudget_poly
#print axioms crownPrefixBlock_runs

end WidthPaper.ReductionComplete.Normalize
