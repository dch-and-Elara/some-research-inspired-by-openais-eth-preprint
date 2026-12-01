import StackSequential
import EasyEmitter
import Mathlib.Data.Fintype.Powerset

namespace WidthPaper.Emitter

def easyPrimitive (zero : Bool) : Machine :=
  StackSequential.joined easyReader (easyWriter zero)

theorem easy_primitive_run (zero : Bool) (s : SAT3) (h : s.clauses.length ≤ 1) :
    ∃ t ≤ s.word.length+204,
      (Program.primitive (easyPrimitive zero)).Runs s.word t
        (fixedInstance zero (easyAnswer s.clauses)).word := by
  obtain ⟨t,ht,hr⟩ := easy_reader_run s h
  obtain ⟨u,hu,hw⟩ := easy_writer_run zero (easyAnswer s.clauses)
  cases hr with
  | primitive hr =>
    cases hw with
    | primitive hw =>
      exact ⟨t+u,by omega,.primitive (StackSequential.execute hr hw)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem fixed_decision (zero accept : Bool) :
    (fixedInstance zero accept).yes (if zero then 0 else 1) ↔ accept = true := by
  cases zero <;> cases accept <;>
    unfold PathInstance.yes PathInstance.derivative <;> decide

/-- Full source-to-target theorem for the syntactic zero/one-clause branch.
The same fixed graphs may be used for the positive and signed promises. -/
theorem easy_primitive_endpoint (zero : Bool) (s : SAT3) (hs : s.clauses.length ≤ 1) :
    let x := fixedInstance zero (easyAnswer s.clauses)
    (x.yes (if zero then 0 else 1) ↔ s.yes) ∧
    x.ValidPath ∧ x.Positive ∧ x.UnitFree ∧ x.ReadAtMost 3 ∧ x.Bipartite ∧
    x.width ≤ 1 ∧ x.word.length ≤ 191 ∧
    ∃ t ≤ s.word.length+204, (Program.primitive (easyPrimitive zero)).Runs s.word t x.word := by
  dsimp only
  obtain ⟨hp,hu,hr,hb,hw⟩ := fixed_structure zero (easyAnswer s.clauses)
  exact ⟨(fixed_decision _ _).trans (easy_iff_sat s hs),
    fixed_path _ _, hp,hu,hr,hb,hw,easy_word_bound _ _,easy_primitive_run zero s hs⟩

end WidthPaper.Emitter
