import Encoding
import EasyPipeline

namespace WidthPaper.FinalEmitter

open Emitter

/-- The final step after a producer has assembled and packed the exact
field stream, in the fixed machine model. -/
theorem wrap_word_producer {p : Program} {input : Word} {x : PathInstance} {t B : Nat}
    (run : p.Runs input t (pathWire x)) (ht : t ≤ B) :
    ∃ u ≤ B + 6*x.word.length+3,
      (Program.then p (.primitive serializer)).Runs input u x.word := by
  obtain ⟨u,hu,hr⟩ := run_encoded_pipeline run ht
  exact ⟨u,by omega,hr⟩

/-- A fixed control scans the variable-count record and the leading
clause-count bits. On the zero-or-one clause branch it outputs the
correct fixed graph. This uniform bound is available on arbitrarily
large binary header values. -/
theorem raw_small_word (s : SAT3) (zero : Bool) (h : s.clauses.length ≤ 1) :
    let x := fixedInstance zero (easyAnswer s.clauses)
    x.ValidPath ∧ x.Positive ∧ x.UnitFree ∧
    (x.yes (if zero then 0 else 1) ↔ s.yes) ∧
    ∃ t ≤ s.word.length+204,
      (Program.primitive (easyPrimitive zero)).Runs s.word t x.word := by
  obtain ⟨hs,hpath,hp,hu,_,_,_,_,hr⟩ := easy_primitive_endpoint zero s h
  exact ⟨hpath,hp,hu,hs,hr⟩

end WidthPaper.FinalEmitter
