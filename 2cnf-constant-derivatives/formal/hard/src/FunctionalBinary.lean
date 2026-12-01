import BinarySAT
import CheckedEmitter

namespace WidthPaper.Emitter

/-- Executable binary wrapper in Lean. This definition is a function on
words, distinct from an implementation by a fixed primitive transition table. -/
def functionalWord (input : Word) (zero signed : Bool) : Option Word := do
  let (s,tail) ← readSAT3 input
  if tail.isEmpty then (checkedEmitter s zero signed).map PathInstance.word else none

theorem functionalWord_encoded (s : SAT3) (zero signed : Bool) :
    functionalWord s.word zero signed = (checkedEmitter s zero signed).map PathInstance.word := by
  have hd : readSAT3 s.word = some (s,[]) := by
    simpa only [List.append_nil] using readSAT3_encoded s []
  simp [functionalWord,hd]

end WidthPaper.Emitter
