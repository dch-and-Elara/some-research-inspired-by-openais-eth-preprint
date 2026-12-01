import ScheduleLivePositiveFields
import ScheduleSerializeReversedBlock

set_option autoImplicit false

namespace WidthPaper.ReductionComplete.Normalize

open FinalHard.Blocks StackWire ReadTwo CNFTrace CNFCompiler FinalTail Emitter

def livePositiveMachine (z : Bool) : Machine :=
  @serializeReversedLayoutBlock (liveFieldsWork z) (liveFieldsBlock z) (liveFieldsOutput z)

def livePositiveBudget (L : Nat) (z : Bool) : Nat :=
  serializeProducedBudget (7*liveFieldBudget L z+2)

theorem livePositiveBudget_poly (z : Bool) : StepPolynomial (fun L => livePositiveBudget L z) :=
  serializeProducedBudget_poly (((StepPolynomial.constant 7).mul (liveFieldBudget_poly z)).add (StepPolynomial.constant 2))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 850000 in
set_option diagnostics true in
/-- The canonical nondegenerate branch runs from the original SAT bits
through both crown tables, field assembly and the final binary word. -/
theorem livePositiveMachine_runs (s : SAT3) (z : Bool) (live : CNFTrace.live (CanonicalTrace.source s)) :
      ∃ x : PathInstance, checkedEmitter (CanonicalTrace.prune s) z false = some x ∧
        ∃ t ≤ livePositiveBudget s.word.length z,
          (livePositiveMachine z).Runs ((livePositiveMachine z).initial s.word) t x.word := by
  exact @serializeReversedLayoutWitness (positiveLiveDataWork z+2) (liveFieldsBlock z) s.word
    (liveFieldBudget s.word.length z) (fun x => checkedEmitter (CanonicalTrace.prune s) z false = some x)
    (liveFieldsBlock_runs s z live)

#print axioms livePositiveBudget_poly
#print axioms livePositiveMachine_runs

end WidthPaper.ReductionComplete.Normalize

