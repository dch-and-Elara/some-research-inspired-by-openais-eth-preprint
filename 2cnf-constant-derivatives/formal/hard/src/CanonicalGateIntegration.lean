import CanonicalEmitterIntegration
import CanonicalBridge

namespace WidthPaper.CanonicalTrace

open Emitter CNFTrace

/-- This is the branch selector that emitPositive actually consumes. Its
budget variable count and both ordered gate arrays share the trace source. -/
theorem actual_positive_inputs (s : SAT3) (h : live (source s)) :
    let p := source s
    positiveInput (prune s) false =
        .nontrivial p.n (numberSchedule publicRankOne (2*p.n+addressWidth p)
          (emittedOne p (Nat.zero_lt_of_lt h.2))) ∧
      positiveInput (prune s) true =
        .nontrivial p.n (numberSchedule publicRankZero (2*p.n+addressWidth p+1)
          (emittedZero p (Nat.zero_lt_of_lt h.2))) := by
  dsimp only
  exact ⟨(positiveInput_nontrivial (prune s) false h.1 h.2).trans
      (congrArg (PositiveInput.nontrivial (source s).n) (scheduledNet_one _ _)),
    (positiveInput_nontrivial (prune s) true h.1 h.2).trans
      (congrArg (PositiveInput.nontrivial (source s).n) (scheduledNet_zero _ _))⟩

end WidthPaper.CanonicalTrace

#print axioms WidthPaper.CanonicalTrace.actual_positive_inputs
#print axioms WidthPaper.Emitter.numbered_one_value
#print axioms WidthPaper.Emitter.numbered_zero_value

