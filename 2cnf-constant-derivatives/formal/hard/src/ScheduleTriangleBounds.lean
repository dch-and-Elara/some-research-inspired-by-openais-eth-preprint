import ScheduleTruthCap
import ScheduleTruthStream
import FiniteGateRows

set_option autoImplicit false

namespace WidthPaper.ReductionComplete.Normalize

open ReadTwo CNFTrace CNFCompiler FinalHard.Blocks FinalEmitter

open private WidthPaper.ReductionComplete.Normalize.truthRows_size from ScheduleTruthDispatch

private theorem streamRowSizes (gs : List (Gate Nat)) (first : Nat) :
    (rowsForGates gs first).length ≤ 4*gs.length ∧
      ∀ row ∈ rowsForGates gs first, row.length ≤ 3 := by
  induction gs generalizing first with
  | nil => simp [rowsForGates]
  | cons g gs ih =>
    obtain ⟨a,b⟩ := ih (first+1)
    obtain ⟨c,d⟩ := WidthPaper.ReductionComplete.Normalize.truthRows_size g (gateOperandA g == gateOperandB g)
    have each : (truthRowsNumeric g first).length ≤ 4 := by
      simpa only [truthRowsNumeric,List.length_map] using c
    constructor
    · simp only [rowsForGates,List.length_append,List.length_cons]
      omega
    · intro r hr
      rw [rowsForGates,List.mem_append] at hr
      rcases hr with hr|hr
      · obtain ⟨raw,hm,rfl⟩ := List.mem_map.mp hr
        simpa only [List.length_map] using d raw hm
      · exact b r hr

theorem triangleSourceBounds (s : SAT3) (zero : Bool)
    (h : 0 < (normalized (CanonicalTrace.source s)).length) :
    let net := Emitter.scheduledNet (CanonicalTrace.source s) zero h
    let R := FinalEmitter.scheduledRawRows net
    let W := net.inputs+net.gates.size
    let M := 15*gateOrdinalEnvelope s.word.length+3
    3*(W+R.length) ≤ M ∧
      (∀ row ∈ R, row.length ≤ 3) ∧
      (∀ row ∈ R, ∀ p ∈ row, p.1 < W) := by
  dsimp only
  let net := Emitter.scheduledNet (CanonicalTrace.source s) zero h
  let R := FinalEmitter.scheduledRawRows net
  let W := net.inputs+net.gates.size
  have wc : W ≤ gateOrdinalEnvelope s.word.length := sourceGateOrdinalCap s zero h
  obtain ⟨len,short⟩ := streamRowSizes net.gates.toList net.inputs
  have nr : R.length ≤ 4*net.gates.size+1 := by
    change (FinalEmitter.scheduledRawRows net).length ≤ _
    rw [← rowsForGates_exact,List.length_append]
    simpa only [Array.length_toList,List.length_cons,List.length_nil,Nat.add_le_add_iff_right] using
      (Nat.add_le_add_right len 1)
  have gs : net.gates.size ≤ W := by dsimp only [W]; omega
  refine ⟨?_,?_,?_⟩
  · change 3*(W+R.length) ≤ 15*gateOrdinalEnvelope s.word.length+3
    omega
  · intro row hr
    change row ∈ FinalEmitter.scheduledRawRows net at hr
    rw [← rowsForGates_exact,List.mem_append,List.mem_singleton] at hr
    rcases hr with hr|rfl
    · exact short row hr
    · exact (by decide : 1 ≤ 3)
  · let p := CanonicalTrace.source s
    let k := addressWidth p
    intro row hr x hx
    change row ∈ FinalEmitter.scheduledRawRows (Emitter.scheduledNet p zero h) at hr
    cases zero with
    | false =>
      rw [Emitter.scheduledNet_one] at hr
      change x.1 < (Emitter.scheduledNet p false h).inputs+(Emitter.scheduledNet p false h).gates.size
      rw [Emitter.scheduledNet_one]
      simpa only [Emitter.numberSchedule,List.size_toArray,List.length_map] using
        (FinalEmitter.raw_rows_valid (checkedOne p h) publicRankOne (2*p.n+k)
          FinalEmitter.publicRankOne_injective FinalEmitter.publicRankOne_bound row hr x hx)
    | true =>
      rw [Emitter.scheduledNet_zero] at hr
      change x.1 < (Emitter.scheduledNet p true h).inputs+(Emitter.scheduledNet p true h).gates.size
      rw [Emitter.scheduledNet_zero]
      simpa only [Emitter.numberSchedule,List.size_toArray,List.length_map] using
        (FinalEmitter.raw_rows_valid (checkedZero p h) publicRankZero (2*p.n+k+1)
          FinalEmitter.publicRankZero_injective FinalEmitter.publicRankZero_bound row hr x hx)

#print axioms triangleSourceBounds

end WidthPaper.ReductionComplete.Normalize

