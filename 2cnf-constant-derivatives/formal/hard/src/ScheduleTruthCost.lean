import ScheduleTruthSource
import ScheduleCost

set_option autoImplicit false

namespace WidthPaper.ReductionComplete.Normalize

open ReadTwo CNFTrace FinalHard.Blocks StackWire

theorem rawRowsBudget_poly (zero : Bool) : StepPolynomial (fun L => rawRowsBudget L zero) := by
  let c := StepPolynomial.constant
  let M := ordinalPolynomial
  let src := gateSourcePolynomial zero
  have h := ((((c 110).mul M).add (c 167)).mul M).add ((c 55).mul M)
  exact (((((src.add ((c 3).mul src)).add ((c 12).mul M)).add (c 80)).add (h.add (c 42))))

open private WidthPaper.ReductionComplete.Normalize.finishReversedWord
  WidthPaper.ReductionComplete.Normalize.finishReversedWord_runs from ScheduleSource

private def rawRowsOutput (zero : Bool) : Bank (rawRowsWork zero) :=
  nextBanks (entryWork zero+62) 12 8

def rawRowsMachine (zero : Bool) : Machine := WidthPaper.ReductionComplete.Normalize.finishReversedWord (rawRowsBlock zero) (rawRowsOutput zero)

set_option maxHeartbeats 3000000 in
/-- The actual SAT input to the complete numeric truth-row stream, including
the final unit row, for each target on the nondegenerate branch. -/
theorem uniformRawRows (zero : Bool) :
    ∃ C e : Nat, ∀ (s : SAT3) (_h : CNFTrace.live (CanonicalTrace.source s))
      (pos : 0 < (normalized (CanonicalTrace.source s)).length),
      let net := Emitter.scheduledNet (CanonicalTrace.source s) zero pos
      ∃ t ≤ C*(s.word.length+1)^e,
        (rawRowsMachine zero).Runs ((rawRowsMachine zero).initial s.word) t
          (numericCNFWire (FinalEmitter.scheduledRawRows net)) := by
  let c := StepPolynomial.constant
  obtain ⟨C,e,bound⟩ := (((c 7).mul (rawRowsBudget_poly zero)).add (c 2))
  refine ⟨C,e,?_⟩
  intro s h pos
  dsimp only
  let B := rawRowsBlock zero
  let d := entryWork zero+62
  let o := rawRowsOutput zero
  let net := Emitter.scheduledNet (CanonicalTrace.source s) zero pos
  let wire := numericCNFWire (FinalEmitter.scheduledRawRows net)
  obtain ⟨u,hu,z,run⟩ := rawRowsBlock_runs s zero h pos
  let q := truthStreamStore [] wire.reverse (net.inputs+net.gates.size) net.output
  have atOutput : twoStores z q o = wire.reverse := (twoStores_right z q 8).trans rfl
  have d₀ : o ≠ 0 := (bank_groups_disjoint (0 : Bank d) (8 : Bank 12)).symm
  have d₁ : o ≠ 1 := (bank_groups_disjoint (1 : Bank d) (8 : Bank 12)).symm
  obtain ⟨t,ht,result⟩ := @WidthPaper.ReductionComplete.Normalize.finishReversedWord_runs
    (rawRowsWork zero) B o d₁ d₀ s.word wire (@twoStores d 12 z q) u run atOutput
  exact ⟨t,ht.trans ((by omega : 7*u+2 ≤ 7*rawRowsBudget s.word.length zero+2).trans (bound _)),result⟩

#print axioms rawRowsBudget_poly
#print axioms uniformRawRows

end WidthPaper.ReductionComplete.Normalize


