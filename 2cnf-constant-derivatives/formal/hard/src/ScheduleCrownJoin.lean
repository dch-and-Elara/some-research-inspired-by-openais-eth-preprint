import ScheduleCrownDimensions
import SchedulePayload

set_option autoImplicit false

namespace WidthPaper.ReductionComplete.Normalize

open FinalHard.Blocks StackWire ReadTwo CNFTrace CNFCompiler

def crownBaseEdgeBank (zero inside : Bool) : Bank (crownLogWork zero) :=
  firstBanks (crownWork zero) 12 (firstBanks (triangleWork zero) 26
    (nextBanks (rawRowsWork zero) 26 (if inside then nextBanks 12 12 8 else firstBanks 12 12 8)))

theorem crownBaseEdgeBank_exact (zero inside : Bool) (s : Store (rawRowsWork zero))
    (w inputs : Nat) (F : Emitter.RawCNF) :
    crownBaseStores zero s w inputs F (crownBaseEdgeBank zero inside) =
      if inside then triangleInternalWire w F else triangleCrossWire w F := by
  cases inside <;>
    simp only [crownBaseStores,crownBaseEdgeBank,twoStores_left,twoStores_right,Bool.false_eq_true,
      if_false,if_true] <;> rfl

def joinedEdgeStore (out : Word) : Store 0 := fun j => if j = 0 then out else []

def joinBaseEdges {d : Nat} (internal cross : Bank d) : Block (d+2) :=
  (pullBank internal (0 : Bank 0) 1).seq (pullBank cross (0 : Bank 0) 1)

theorem joinBaseEdges_runs {d : Nat} (internal cross : Bank d) (s : Store d)
    (w : Nat) (F : Emitter.RawCNF)
    (hi : s internal = triangleInternalWire w F)
    (hc : s cross = triangleCrossWire w F) :
    (joinBaseEdges internal cross).Run (twoStores s (joinedEdgeStore []))
      (6*(s internal).length+2+(6*(s cross).length+2))
      (twoStores s (joinedEdgeStore (numericCNFWire (numericTriangleEdges w F)).reverse)) := by
  have format (u v : Word) : put (joinedEdgeStore u) 0 v = joinedEdgeStore v := by
    funext j
    fin_cases j <;> rfl
  have A := pullBank_runs internal (0 : Bank 0) 1 (by decide) s (joinedEdgeStore []) rfl
  have B := pullBank_runs cross (0 : Bank 0) 1 (by decide) s (joinedEdgeStore (s internal)) rfl
  simp only [show joinedEdgeStore [] 0 = [] from rfl,List.append_nil,format] at A
  simp only [show joinedEdgeStore (s internal) 0 = s internal from rfl,format] at B
  have exact : s cross ++ s internal = (numericCNFWire (numericTriangleEdges w F)).reverse := by
    simp only [hi,hc,triangleInternalWire,triangleCrossWire,numericTriangleEdges,numericCNFWire,
      List.flatMap_append,List.reverse_append]
  rw [exact] at B
  exact Block.seq_run A B

abbrev joinedCrownWork (zero : Bool) := crownLogWork zero+20+2

def crownJoinedBlock (zero : Bool) : Block (joinedCrownWork zero) :=
  let d := crownLogWork zero+20
  let l := firstBanks (crownLogWork zero) 18
  (liftBlock (firstBanks d 0) (crownDimensionsBlock zero)).seq
    (joinBaseEdges (l (crownBaseEdgeBank zero true)) (l (crownBaseEdgeBank zero false)))

def crownJoinedBudget (L : Nat) (zero : Bool) : Nat := 13*crownDimensionsBudget L zero+4

theorem crownJoinedBudget_poly (zero : Bool) : StepPolynomial (fun L => crownJoinedBudget L zero) :=
  ((StepPolynomial.constant 13).mul (crownDimensionsBudget_poly zero)).add (StepPolynomial.constant 4)

set_option maxHeartbeats 3000000 in
/-- Join the two certified edge words in the order expected by the
positive tail while keeping the truth rows and dimension fields. -/
theorem crownJoinedBlock_runs (s : SAT3) (zero : Bool) (live : CNFTrace.live (CanonicalTrace.source s)) :
    let net := Emitter.scheduledNet (CanonicalTrace.source s) zero (Nat.zero_lt_of_lt live.2)
    let w := net.inputs+net.gates.size
    let F := FinalEmitter.scheduledRawRows net
    let base := 3*(w+F.length)
    let padded := base+padCount (base-net.inputs)
    let m := padded-net.inputs
    ∃ t ≤ crownJoinedBudget s.word.length zero, ∃ source : Store (rawRowsWork zero),
      let q : Store (crownLogWork zero+20) := @twoStores (crownLogWork zero) 18 (crownBaseStores zero source w net.inputs F)
        (crownOffsetResult padded m (CanonicalTrace.source s).n (Nat.clog 2 m) zero)
      (crownJoinedBlock zero).Run ((crownJoinedBlock zero).machine.initial s.word).stack t
        (@twoStores (crownLogWork zero+20) 0 q (joinedEdgeStore (numericCNFWire (numericTriangleEdges w F)).reverse)) ∧
      source (triangleRowsTape zero) = (numericCNFWire F).reverse ∧
      source (triangleWiresCount zero) = marks w := by
  dsimp only
  let net := Emitter.scheduledNet (CanonicalTrace.source s) zero (Nat.zero_lt_of_lt live.2)
  let w := net.inputs+net.gates.size
  let F := FinalEmitter.scheduledRawRows net
  let base := 3*(w+F.length)
  let padded := base+padCount (base-net.inputs)
  let m := padded-net.inputs
  obtain ⟨u,hu,source,A,rows,wires⟩ := crownDimensionsBlock_runs s zero live
  let q : Store (crownLogWork zero+20) := @twoStores (crownLogWork zero) 18 (crownBaseStores zero source w net.inputs F)
    (crownOffsetResult padded m (CanonicalTrace.source s).n (Nat.clog 2 m) zero)
  let l := firstBanks (crownLogWork zero) 18
  let i := l (crownBaseEdgeBank zero true)
  let c := l (crownBaseEdgeBank zero false)
  have hi : q i = triangleInternalWire w F :=
    (twoStores_left _ _ _).trans (crownBaseEdgeBank_exact zero true source w net.inputs F)
  have hc : q c = triangleCrossWire w F :=
    (twoStores_left _ _ _).trans (crownBaseEdgeBank_exact zero false source w net.inputs F)
  have B := joinBaseEdges_runs i c q w F hi hc
  have blank : joinedEdgeStore [] = fun _ => [] := by
    funext j
    simp [joinedEdgeStore]
  have left := lift_first_run (joinedEdgeStore []) A
  have initial := twoStores_initial (b := 0) (crownDimensionsBlock zero) (crownJoinedBlock zero) s.word
  rw [← blank] at initial
  rw [initial] at left
  have noIn (b : Bool) : (l (crownBaseEdgeBank zero b)).val ≠ 0 := by
    unfold l crownBaseEdgeBank
    cases b <;> change rawRowsWork zero+2+_ ≠ 0 <;> omega
  have bound (b : Bool) :
      (q (l (crownBaseEdgeBank zero b))).length ≤ u := by
    have grow := grow_on_bank A (l (crownBaseEdgeBank zero b))
    have empty : ((crownDimensionsBlock zero).machine.initial s.word).stack
        (l (crownBaseEdgeBank zero b)) = [] := by
      change (if (l (crownBaseEdgeBank zero b)).val = 0 then s.word else []) = []
      rw [if_neg (noIn b)]
    rw [empty,List.length_nil,Nat.zero_add] at grow
    exact grow
  have h₁ := bound true
  have h₂ := bound false
  refine ⟨_,?_,source,Block.seq_run left B,rows,wires⟩
  change u+(6*(q i).length+2+(6*(q c).length+2)) ≤ 13*crownDimensionsBudget s.word.length zero+4
  change (q i).length ≤ u at h₁
  change (q c).length ≤ u at h₂
  omega

#print axioms joinBaseEdges_runs
#print axioms crownJoinedBudget_poly
#print axioms crownJoinedBlock_runs

end WidthPaper.ReductionComplete.Normalize
