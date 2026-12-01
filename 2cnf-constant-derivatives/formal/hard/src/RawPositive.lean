import CanonicalEmitterIntegration
import MachineEndpoint

namespace WidthPaper.FinalEmitter

/-- Keep the actual numerical producer as an independent executable
endpoint. Neither this function nor the finite graph semantics invokes a SAT solver. -/
abbrev rawPositiveWord (zero : Bool) (w : Word) : Option Word :=
  CanonicalTrace.emitWord w zero false

theorem raw_positive_success {s : SAT3} {zero : Bool} {out : Word}
    (h : rawPositiveWord zero s.word = some out) :
    ∃ x : PathInstance, x.word = out ∧ x.ValidPath ∧ x.UnitFree ∧ x.Positive :=
  CanonicalTrace.emitWord_shape h

/-- For encoded inputs the source and its canonical form describe the same
SAT language, including the reduction's treatment of redundant clauses.
The positive constructor can read either typed result without reparsing. -/
theorem actual_input_word (s : SAT3) (z : Bool) :
    rawPositiveWord z s.word =
      (Emitter.checkedEmitter (CanonicalTrace.prune s) z false).map PathInstance.word :=
  CanonicalTrace.emitWord_encoded s z false

end WidthPaper.FinalEmitter
