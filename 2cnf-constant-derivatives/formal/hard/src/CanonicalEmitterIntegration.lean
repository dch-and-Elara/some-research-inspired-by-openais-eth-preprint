import CanonicalTraceIntegration
import CheckedEmitter

namespace WidthPaper.CanonicalTrace

/-- Binary entry for the executable producer. Both positive targets and
both signed lifts use the same surviving-ID preprocessing. -/
def emitWord (input : Word) (zero signed : Bool) : Option Word := do
  let (s,tail) ← readSAT3 input
  if tail.isEmpty then
    (Emitter.checkedEmitter (prune s) zero signed).map PathInstance.word
  else none

theorem emitWord_encoded (s : SAT3) (zero signed : Bool) :
    emitWord s.word zero signed =
      (Emitter.checkedEmitter (prune s) zero signed).map PathInstance.word := by
  have hd : readSAT3 s.word = some (s,[]) := by
    simpa only [List.append_nil] using readSAT3_encoded s []
  simp [emitWord,hd]

theorem emitWord_shape {s : SAT3} {zero signed : Bool} {output : Word}
    (h : emitWord s.word zero signed = some output) :
    ∃ x : PathInstance, x.word = output ∧ x.ValidPath ∧ x.UnitFree ∧
      (if signed then x.ReadAtMost 3 ∧ x.Bipartite else x.Positive) := by
  rw [emitWord_encoded] at h
  cases he : Emitter.checkedEmitter (prune s) zero signed with
  | none => simp [he] at h
  | some x => exact ⟨x,by simpa [he] using h,Emitter.checkedEmitter_sound he⟩

/-- The final serialization is charged on the actual formula returned by
the common entry. Its input is the already assembled field stream. -/
theorem emitWord_serializer {s : SAT3} {zero signed : Bool} {x : PathInstance}
    (h : Emitter.checkedEmitter (prune s) zero signed = some x) :
    emitWord s.word zero signed = some x.word ∧
      ∃ t ≤ 6*x.word.length+2,
        (Program.primitive Emitter.serializer).Runs (Emitter.pathWire x) t x.word := by
  refine ⟨by simp [emitWord_encoded,h],?_⟩
  exact (Emitter.checkedEmitter_encode h).2

end WidthPaper.CanonicalTrace

#print axioms WidthPaper.CanonicalTrace.emitWord_encoded
#print axioms WidthPaper.CanonicalTrace.emitWord_shape
#print axioms WidthPaper.CanonicalTrace.emitWord_serializer

