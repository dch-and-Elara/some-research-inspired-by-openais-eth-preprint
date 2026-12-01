import ScheduleCrownLogSource
import ScheduleCrownOffsetLoad
import ScheduleCrownOffsetExact

set_option autoImplicit false

namespace WidthPaper.ReductionComplete.Normalize

open FinalHard.Blocks StackWire ReadTwo CNFTrace CNFCompiler FinalTail

open private WidthPaper.ReductionComplete.Normalize.halfStore from ScheduleCrownLog

abbrev crownLogWork (zero : Bool) := crownWork zero+14

def crownCountBank (zero : Bool) (j : Bank 12) : Bank (crownLogWork zero) :=
  firstBanks (crownWork zero) 12 (nextBanks (triangleWork zero) 26 (firstBanks 12 12 j))

def crownRawBank (zero : Bool) (j : Bank (rawRowsWork zero)) : Bank (crownLogWork zero) :=
  firstBanks (crownWork zero) 12 (firstBanks (triangleWork zero) 26 (firstBanks (rawRowsWork zero) 26 j))

def crownBitsBank (zero : Bool) : Bank (crownLogWork zero) :=
  nextBanks (crownWork zero) 12 8

def crownBaseStores (zero : Bool) (source : Store (rawRowsWork zero))
    (w inputs : Nat) (F : Emitter.RawCNF) : Store (crownLogWork zero) :=
  let base := 3*(w+F.length)
  let padded := base+padCount (base-inputs)
  let edges := twoStores (crossStore [] (triangleCrossWire w F) 0)
    (triangleStore 0 (w+F.length) (triangleInternalWire w F))
  twoStores (twoStores (twoStores source edges) (crownCountsResult base inputs))
    (WidthPaper.ReductionComplete.Normalize.halfStore 0 0 (Nat.clog 2 (padded-inputs)))

def crownDimensionsBlock (zero : Bool) : Block (crownLogWork zero+20) :=
  (liftBlock (firstBanks (crownLogWork zero) 18) (crownLogSourceBlock zero)).seq
    (crownOffsetsAfter (crownCountBank zero 5) (crownCountBank zero 7)
      (crownRawBank zero (triangleDenseOrdinal zero)) (crownBitsBank zero) zero)

def crownDimensionEnvelope (L : Nat) : Nat := 15*gateOrdinalEnvelope L+3*L+6

def crownDimensionsBudget (L : Nat) (zero : Bool) : Nat :=
  let M := crownDimensionEnvelope L
  crownLogSourceBudget L zero+24*M+8+crownOffsetBudget M

theorem crownDimensionsBudget_poly (zero : Bool) : StepPolynomial (fun L => crownDimensionsBudget L zero) := by
  let c := StepPolynomial.constant
  let M := (((c 15).mul ordinalPolynomial).add ((c 3).mul StepPolynomial.identity)).add (c 6)
  have h := (crownLogSourceBudget_poly zero).add
    ((((c 24).mul M).add (c 8)).add (((((((c 6).mul (c (2^31))).mul M)).add (c 2)).mul (c 31)).add (c 1)))
  change StepPolynomial (fun L => crownLogSourceBudget L zero +
    (24*crownDimensionEnvelope L+8+((6*2^31*crownDimensionEnvelope L+2)*31+1))) at h
  simpa only [crownDimensionsBudget,crownOffsetBudget,Nat.mul_assoc,Nat.add_assoc] using h

set_option maxHeartbeats 3000000 in
/-- Both exact edge sections, truth rows and the complete numeric fields
for the two crowns are produced on one execution from the raw SAT word. -/
theorem crownDimensionsBlock_runs (s : SAT3) (zero : Bool) (live : CNFTrace.live (CanonicalTrace.source s)) :
    let pos := Nat.zero_lt_of_lt live.2
    let net := Emitter.scheduledNet (CanonicalTrace.source s) zero pos
    let w := net.inputs+net.gates.size
    let F := FinalEmitter.scheduledRawRows net
    let base := 3*(w+F.length)
    let padded := base+padCount (base-net.inputs)
    let m := padded-net.inputs
    ∃ t ≤ crownDimensionsBudget s.word.length zero, ∃ source : Store (rawRowsWork zero),
      (crownDimensionsBlock zero).Run ((crownDimensionsBlock zero).machine.initial s.word).stack t
        (twoStores (crownBaseStores zero source w net.inputs F)
          (crownOffsetResult padded m (CanonicalTrace.source s).n (Nat.clog 2 m) zero)) ∧
      source (triangleRowsTape zero) = (numericCNFWire F).reverse ∧
      source (triangleWiresCount zero) = marks w := by
  dsimp only
  let n := (CanonicalTrace.source s).n
  let pos := Nat.zero_lt_of_lt live.2
  let net := Emitter.scheduledNet (CanonicalTrace.source s) zero pos
  let w := net.inputs+net.gates.size
  let F := FinalEmitter.scheduledRawRows net
  let base := 3*(w+F.length)
  let padded := base+padCount (base-net.inputs)
  let m := padded-net.inputs
  let q := Nat.clog 2 m
  let M := crownDimensionEnvelope s.word.length
  obtain ⟨u,hu,source,A,rows,wires,dense⟩ := crownLogSourceBlock_retainsDense_runs s zero live
  let z := crownBaseStores zero source w net.inputs F
  have size (j : Bank 12) : z (crownCountBank zero j) =
      crownCountsResult base net.inputs (firstBanks 12 12 j) := by
    simp only [z,crownBaseStores,crownCountBank,twoStores_left,twoStores_right,base]
  have a : z (crownCountBank zero 5) = marks padded :=
    (size 5).trans ((twoStores_left _ _ _).trans rfl)
  have b : z (crownCountBank zero 7) = marks m :=
    (size 7).trans ((twoStores_left _ _ _).trans rfl)
  have d : z (crownRawBank zero (triangleDenseOrdinal zero)) = marks n := by
    simp only [z,crownBaseStores,crownRawBank,twoStores_left,dense,n]
  have e : z (crownBitsBank zero) = marks q := (twoStores_right _ _ _).trans rfl
  obtain ⟨v,_,_⟩ := triangleSourceBounds s zero pos
  change base ≤ 15*gateOrdinalEnvelope s.word.length+3 at v
  have pad : padCount (base-net.inputs) ≤ 3 := by
    unfold padCount
    split
    · decide
    · split <;> decide
  have nL : n ≤ 3*s.word.length := CanonicalTrace.source_bit_bound s
  have x : padded ≤ M := by dsimp only [padded,M,crownDimensionEnvelope]; omega
  have y : m ≤ M := (Nat.sub_le ..).trans x
  have qM : q ≤ M := (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr
    (y.trans (Nat.le_of_lt Nat.lt_two_pow_self))
  have cap : max (max padded m) (max n q) ≤ M := by
    simp only [max_le_iff]
    exact ⟨⟨x,y⟩,⟨by dsimp only [M,crownDimensionEnvelope]; omega,qM⟩⟩
  obtain ⟨t,ht,B⟩ := crownOffsetsAfter_runs _ _ _ _ z padded m n q M zero a b d e cap
    (by dsimp only [M,crownDimensionEnvelope]; omega)
  let blank : Store 18 := fun _ => []
  have left := lift_first_run blank A
  rw [twoStores_initial (crownLogSourceBlock zero) (crownDimensionsBlock zero) s.word] at left
  refine ⟨u+t,?_,source,Block.seq_run left B,rows,wires⟩
  change u+t ≤ crownLogSourceBudget s.word.length zero+24*M+8+crownOffsetBudget M
  omega

#print axioms crownDimensionsBudget_poly
#print axioms crownDimensionsBlock_runs

end WidthPaper.ReductionComplete.Normalize
