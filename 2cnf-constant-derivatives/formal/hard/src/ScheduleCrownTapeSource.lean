import ScheduleCrownPrefix
import ScheduleCrownTapes

set_option autoImplicit false

namespace WidthPaper.ReductionComplete.Normalize

open FinalHard.Blocks StackWire ReadTwo CNFTrace CNFCompiler FinalTail

abbrev crownPrefixWork (zero : Bool) := joinedCrownWork zero+14+14

def prefixOldBank (zero : Bool) (j : Bank (joinedCrownWork zero)) : Bank (crownPrefixWork zero) :=
  firstBanks (joinedCrownWork zero+14) 12 (firstBanks (joinedCrownWork zero) 12 j)

def prefixDimensionBank (zero : Bool) (j : Bank 18) : Bank (crownPrefixWork zero) :=
  prefixOldBank zero (joinedDimensionBank zero j)

def prefixEdgesBank (zero : Bool) : Bank (crownPrefixWork zero) :=
  nextBanks (joinedCrownWork zero+14) 12 8

private def prefixPublicInputs (zero : Bool) : Bank (crownPrefixWork zero) :=
  prefixOldBank zero (firstBanks (crownLogWork zero+20) 0
    (firstBanks (crownLogWork zero) 18 (crownCountBank zero 4)))

private def prefixRoutes (zero : Bool) : CrownTapeBanks (crownPrefixWork zero) :=
  ⟨prefixPublicInputs zero,prefixDimensionBank zero 0,prefixDimensionBank zero 4,
   prefixDimensionBank zero 5,prefixDimensionBank zero 1⟩

theorem crownPrefixDim_exact (zero : Bool) (s : Store (rawRowsWork zero)) (w i n : Nat)
    (F : Emitter.RawCNF) (j : Bank 18) :
    let base := 3*(w+F.length)
    let a := base+padCount (base-i)
    let m := a-i
    crownPrefixStore zero s w i n F (prefixDimensionBank zero j) =
      crownOffsetResult a m n (Nat.clog 2 m) zero j := by
  simp only [crownPrefixStore,prefixDimensionBank,prefixOldBank,joinedDimensionBank,twoStores_left,twoStores_right]

theorem crownPrefixEdge_exact (zero : Bool) (s : Store (rawRowsWork zero)) (w i n : Nat)
    (F : Emitter.RawCNF) :
    crownPrefixStore zero s w i n F (prefixEdgesBank zero) = positivePrefixEdges w i n F zero :=
  (twoStores_right _ _ _).trans rfl

private theorem crownPrefixInputs_exact (zero : Bool) (s : Store (rawRowsWork zero)) (w i n : Nat)
    (F : Emitter.RawCNF) :
    crownPrefixStore zero s w i n F (prefixPublicInputs zero) = marks i := by
  simp only [crownPrefixStore,prefixPublicInputs,prefixOldBank,crownCountBank,crownBaseStores,twoStores_left,twoStores_right]
  rfl

abbrev crownTapeSourceWork (zero : Bool) := crownTapeWork (crownPrefixWork zero)

def crownTapeSourceBlock (zero : Bool) : Block (crownTapeSourceWork zero) :=
  let d := crownPrefixWork zero
  (liftBlock (firstBanks (d+14+14) 26)
    (liftBlock (firstBanks (d+14) 12)
      (liftBlock (firstBanks d 12) (crownPrefixBlock zero)))).seq
    (crownTapesAfter (prefixRoutes zero))

def crownTapeSourceBudget (L : Nat) (zero : Bool) : Nat :=
  let T := crownPrefixBudget L zero
  T+200*(L+T+1)^2

theorem crownTapeSourceBudget_poly (zero : Bool) : StepPolynomial (fun L => crownTapeSourceBudget L zero) := by
  let T := crownPrefixBudget_poly zero
  let S := (StepPolynomial.identity.add T).add (StepPolynomial.constant 1)
  simpa only [crownTapeSourceBudget,pow_two] using T.add ((StepPolynomial.constant 200).mul (S.mul S))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3800000 in
/-- Continue the same original SAT-word execution through generation of
the three actual inner-crown endpoint tapes, keeping the edge prefix. -/
theorem crownTapeSourceBlock_runs (s : SAT3) (zero : Bool) (live : CNFTrace.live (CanonicalTrace.source s)) :
    let net := Emitter.scheduledNet (CanonicalTrace.source s) zero (Nat.zero_lt_of_lt live.2)
    let w := net.inputs+net.gates.size
    let F := FinalEmitter.scheduledRawRows net
    let n := (CanonicalTrace.source s).n
    let base := 3*(w+F.length)
    let a := base+padCount (base-net.inputs)
    let p := payloadSize zero n
    ∃ t ≤ crownTapeSourceBudget s.word.length zero, ∃ source : Store (rawRowsWork zero),
      (crownTapeSourceBlock zero).Run ((crownTapeSourceBlock zero).machine.initial s.word).stack t
        (crownTapesResult (crownPrefixStore zero source w net.inputs n F)
          net.inputs a p (a+p) (a-net.inputs)) ∧
      source (triangleRowsTape zero) = (numericCNFWire F).reverse ∧
      source (triangleWiresCount zero) = marks w := by
  dsimp only
  let net := Emitter.scheduledNet (CanonicalTrace.source s) zero (Nat.zero_lt_of_lt live.2)
  let w := net.inputs+net.gates.size
  let F := FinalEmitter.scheduledRawRows net
  let n := (CanonicalTrace.source s).n
  let base := 3*(w+F.length)
  let a := base+padCount (base-net.inputs)
  let p := payloadSize zero n
  let m := a-net.inputs
  let S := s.word.length+crownPrefixBudget s.word.length zero
  obtain ⟨u,hu,source,A,rows,wires⟩ := crownPrefixBlock_runs s zero live
  let q := crownPrefixStore zero source w net.inputs n F
  change (crownPrefixBlock zero).Run ((crownPrefixBlock zero).machine.initial s.word).stack u q at A
  have reads (j : Bank 18) : q (prefixDimensionBank zero j) =
      crownOffsetResult a m n (Nat.clog 2 m) zero j :=
    crownPrefixDim_exact zero source w net.inputs n F j
  have fitsDimension (j : Bank 18) (i : Nat) (h : crownOffsetResult a m n (Nat.clog 2 m) zero j = marks i) :
      i ≤ S := by
    have t := grow_on_bank A (prefixDimensionBank zero j)
    have cap : (((crownPrefixBlock zero).machine.initial s.word).stack (prefixDimensionBank zero j)).length ≤ s.word.length := by
      change (if (prefixDimensionBank zero j).val = 0 then s.word else []).length ≤ s.word.length
      split
      · exact le_rfl
      · exact Nat.zero_le _
    rw [reads j,h,marks_len] at t
    exact t.trans (Nat.add_le_add cap hu)
  have wh : net.inputs ≤ w := Nat.le_add_right _ _
  have tri : 3*net.inputs ≤ a := by dsimp only [a,base]; omega
  obtain ⟨v,hv,B⟩ := crownTapesAfter_runs q (prefixRoutes zero) net.inputs a p (a+p) m S
    (crownPrefixInputs_exact zero source w net.inputs n F)
    ((reads 0).trans rfl) ((reads 4).trans rfl) ((reads 5).trans rfl) ((reads 1).trans rfl)
    tri (fitsDimension 5 (a+p) rfl) (fitsDimension 6 (a+p+m) rfl)
  let d := crownPrefixWork zero
  let z : Store 12 := fun _ => []
  let b : Store 26 := fun _ => []
  let start := lift_first_run b (lift_first_run z (lift_first_run z A))
  have state : crownTapesInput ((crownPrefixBlock zero).machine.initial s.word).stack =
      ((crownTapeSourceBlock zero).machine.initial s.word).stack := by
    unfold crownTapesInput
    rw [@twoStores_initial d 12 (crownPrefixBlock zero) Block.skip s.word,
      @twoStores_initial (d+14) 12 Block.skip Block.skip s.word,
      @twoStores_initial (d+14+14) 26 Block.skip (crownTapeSourceBlock zero) s.word]
  change (liftBlock (firstBanks (d+14+14) 26)
    (liftBlock (firstBanks (d+14) 12) (liftBlock (firstBanks d 12) (crownPrefixBlock zero)))).Run
      (crownTapesInput ((crownPrefixBlock zero).machine.initial s.word).stack) u (crownTapesInput q) at start
  rw [state] at start
  refine ⟨u+v,?_,source,Block.seq_run start B,rows,wires⟩
  change u+v ≤ crownPrefixBudget s.word.length zero+200*(S+1)^2
  omega

#print axioms crownTapeSourceBudget_poly
#print axioms crownTapeSourceBlock_runs

end WidthPaper.ReductionComplete.Normalize
