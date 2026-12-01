import SchedulePositiveEdgeSource

set_option autoImplicit false

namespace WidthPaper.ReductionComplete.Normalize

open FinalHard.Blocks StackWire CNFTrace

open private WidthPaper.ReductionComplete.Normalize.positiveEdgeBank from SchedulePositiveEdgeSource
open private WidthPaper.ReductionComplete.Normalize.finishReversedWord
  WidthPaper.ReductionComplete.Normalize.finishReversedWord_runs from ScheduleSource
open private WidthPaper.ReductionComplete.Normalize.innerWork from SchedulePositiveEdgeSource

private abbrev outputBank := WidthPaper.ReductionComplete.Normalize.positiveEdgeBank
private abbrev beforeOuter (zero : Bool) := WidthPaper.ReductionComplete.Normalize.innerWork zero+14

def positiveEdgeSourceMachine (zero : Bool) : Machine :=
  WidthPaper.ReductionComplete.Normalize.finishReversedWord (positiveEdgeSourceBlock zero) (outputBank zero)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2400000 in
/-- The primitive machine returns the complete pre-normalization
positive edge word in forward order, with a uniform bound in input bits. -/
theorem uniformPositiveEdgeSource (zero : Bool) :
    ∃ C e : Nat, ∀ (s : SAT3) (live : CNFTrace.live (CanonicalTrace.source s)),
      let net := Emitter.scheduledNet (CanonicalTrace.source s) zero (Nat.zero_lt_of_lt live.2)
      let w := net.inputs+net.gates.size
      let F := FinalEmitter.scheduledRawRows net
      ∃ t ≤ C*(s.word.length+1)^e, (positiveEdgeSourceMachine zero).Runs
        ((positiveEdgeSourceMachine zero).initial s.word) t
        (positiveEdgeWord w net.inputs (CanonicalTrace.source s).n F zero) := by
  let c := StepPolynomial.constant
  obtain ⟨C,e,cap⟩ := ((c 7).mul (positiveEdgeBudget_poly zero)).add (c 2)
  refine ⟨C,e,?_⟩
  intro s live
  dsimp only
  let net := Emitter.scheduledNet (CanonicalTrace.source s) zero (Nat.zero_lt_of_lt live.2)
  let w := net.inputs+net.gates.size
  let F := FinalEmitter.scheduledRawRows net
  let out := positiveEdgeWord w net.inputs (CanonicalTrace.source s).n F zero
  obtain ⟨u,hu,z,run,read,_⟩ := positiveEdgeSourceBlock_runs s zero live
  have i₀ : outputBank zero ≠ 0 := (bank_groups_disjoint (0 : Bank (beforeOuter zero)) (firstBanks 12 2 8)).symm
  have i₁ : outputBank zero ≠ 1 := (bank_groups_disjoint (1 : Bank (beforeOuter zero)) (firstBanks 12 2 8)).symm
  obtain ⟨t,ht,actual⟩ := WidthPaper.ReductionComplete.Normalize.finishReversedWord_runs
    (positiveEdgeSourceBlock zero) (outputBank zero) i₁ i₀ s.word out z u run read
  exact ⟨t,ht.trans ((Nat.add_le_add_right (Nat.mul_le_mul_left 7 hu) 2).trans (cap _)),actual⟩

#print axioms uniformPositiveEdgeSource

end WidthPaper.ReductionComplete.Normalize
