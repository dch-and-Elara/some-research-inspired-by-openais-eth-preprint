import ReductionParser
import CanonicalEmitterIntegration
import SignedWord

set_option autoImplicit false

namespace WidthPaper.ReductionComplete

open Emitter

/-- The raw entry rejects a word that is outside the canonical SAT3 encoding. -/
def canonicalInstance (w : Word) (zero signed : Bool) (girth : Nat) :
    Option PathInstance := do
  let s ← readCanonical w
  SignedWord.compile s zero signed girth

def canonicalWord (w : Word) (zero signed : Bool) (girth : Nat) :
    Option Word :=
  (canonicalInstance w zero signed girth).map PathInstance.word

theorem canonicalWord_encoded (s : SAT3) (zero signed : Bool) (girth : Nat) :
    canonicalWord s.word zero signed girth = SignedWord.emitWord s.word zero signed girth := by
  simp [canonicalWord,canonicalInstance,readCanonical_encoded,SignedWord.emitWord,
    SignedWord.instanceOf_encoded]

theorem canonicalWord_invalid {w : Word} (h : readCanonical w = none)
    (zero signed : Bool) (girth : Nat) :
    canonicalWord w zero signed girth = none ∧ ¬ SAT3Language w := by
  refine ⟨by simp [canonicalWord,canonicalInstance,h],?_⟩
  rw [← readCanonical_language]
  simp [h]

/-- A separate decision result, so rejection need not be encoded as a SAT input. -/
def acceptedWord (w : Word) (zero signed : Bool) (girth : Nat) : Prop :=
  ∃ x, canonicalInstance w zero signed girth = some x ∧ x.yes (if zero then 0 else 1)

#print axioms canonicalWord_encoded
#print axioms canonicalWord_invalid

end WidthPaper.ReductionComplete

