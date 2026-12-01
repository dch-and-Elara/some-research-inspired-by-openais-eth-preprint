import SignedWord
import ChoiceWriter
import EasyPipeline

set_option autoImplicit false

namespace WidthPaper.SignedWord

open Emitter CNFTrace SignedLift

private theorem small_positive_input (s : SAT3) (zero : Bool) (small : s.clauses.length ≤ 1) :
    positiveInput (CanonicalTrace.prune s) zero = .fixed (easyAnswer s.clauses) := by
  let p := CanonicalTrace.source s
  have len : p.clauses.length = (normalized s).length := by
    simp [p,CanonicalTrace.source,canonicalDense,CanonicalTrace.prune]
  have normLen : (normalized p).length ≤ 1 :=
    (CanonicalTrace.normalized_length p).trans
      (len.le.trans ((CanonicalTrace.normalized_length s).trans small))
  have sourceTruth : p.yes ↔ s.yes :=
    (canonicalDense_yes (CanonicalTrace.prune s)).trans (normalized_sat s)
  have srcAnswer : easyAnswer s.clauses = true ↔ p.yes :=
    (easy_iff_sat s small).trans sourceTruth.symm
  change (if [] ∈ normalized p then PositiveInput.fixed false else
    if h : 1 < (normalized p).length then
      PositiveInput.nontrivial p.n (scheduledNet p zero (Nat.zero_lt_of_lt h))
    else PositiveInput.fixed true) = _
  by_cases empty : [] ∈ normalized p
  · have ans : easyAnswer s.clauses = false := by
      cases eq : easyAnswer s.clauses
      · rfl
      · exact (empty_clause_no p empty (srcAnswer.mp eq)).elim
    simp [empty,ans]
  · have ans := srcAnswer.mpr (at_most_one_yes p empty normLen)
    simp [empty,not_lt_of_ge normLen,ans]

private theorem checkedSmall (s : SAT3) (zero : Bool) (small : s.clauses.length ≤ 1) :
    checkedEmitter (CanonicalTrace.prune s) zero false = some (fixedInstance zero (easyAnswer s.clauses)) := by
  have input := small_positive_input s zero small
  have functional : emitFunctional (CanonicalTrace.prune s) zero false =
      some (fixedInstance zero (easyAnswer s.clauses)) := by
    unfold emitFunctional emitPositive
    rw [input]
    generalize easyAnswer s.clauses = a
    cases zero <;> cases a <;> rfl
  unfold checkedEmitter
  rw [functional]
  generalize easyAnswer s.clauses = a
  cases zero <;> cases a <;> rfl

private theorem fixed_nonempty (zero answer : Bool) : (fixedInstance zero answer).clauses ≠ [] := by
  cases zero <;> cases answer <;> decide

def fixedSigned (g : Nat) (zero answer : Bool) : PathInstance :=
  liftNumbered (fixedInstance zero answer) (fixed_path zero answer)
    (fixed_structure zero answer).2.1 (fixed_nonempty zero answer) g zero

def smallProgram (g : Nat) (zero : Bool) : Program :=
  .then (.primitive easyReader)
    (.primitive (choiceWriter (fixedSigned g zero true).word (fixedSigned g zero false).word))

/-- For the syntactic zero/one-clause branch, the same raw signed word has
an unconditional ordinary stack-machine run. The control depends on the
fixed girth parameter and target, and the reader handles arbitrary IDs. -/
theorem small_signed_word_machine (s : SAT3) (small : s.clauses.length ≤ 1)
    (g : Nat) (zero : Bool) :
    let x := fixedSigned g zero (easyAnswer s.clauses)
    emitWord s.word zero true g = some x.word ∧
    numericGirth x g ∧ (x.yes (if zero then 0 else 1) ↔ SAT3Language s.word) ∧
    ∃ steps ≤ s.word.length+x.word.length+14, (smallProgram g zero).Runs s.word steps x.word := by
  let answer := easyAnswer s.clauses
  let x := fixedSigned g zero answer
  have parsed : readSAT3 s.word = some (s,[]) := by
    simpa only [List.append_nil] using readSAT3_encoded s []
  have result := signed_word_exact parsed zero (checkedSmall s zero small)
    (fixed_nonempty zero answer) g
  obtain ⟨word,_,_,_,_,_,_,_,girth,decision⟩ := result
  obtain ⟨t,ht,reader⟩ := easy_reader_run s small
  have writer : (Program.primitive
      (choiceWriter (fixedSigned g zero true).word (fixedSigned g zero false).word)).Runs
      [answer] (x.word.length+1) x.word := by
    change (Program.primitive
      (choiceWriter (fixedSigned g zero true).word (fixedSigned g zero false).word)).Runs
      [easyAnswer s.clauses] ((fixedSigned g zero (easyAnswer s.clauses)).word.length+1)
      (fixedSigned g zero (easyAnswer s.clauses)).word
    generalize easyAnswer s.clauses = a
    cases a
    · exact choiceWriter_runs_choose _ _ false
    · exact choiceWriter_runs_choose _ _ true
  have src : (fixedInstance zero answer).yes (if zero then 0 else 1) ↔ SAT3Language s.word :=
    (fixed_decision zero answer).trans ((easy_iff_sat s small).trans (sat3_language_encoded s).symm)
  have bound : t+1+(x.word.length+1) ≤ s.word.length+x.word.length+14 := by omega
  exact ⟨word,girth,decision.trans src,t+1+(x.word.length+1),bound,.then reader writer⟩

end WidthPaper.SignedWord

#print axioms WidthPaper.SignedWord.fixedSigned
#print axioms WidthPaper.SignedWord.small_signed_word_machine
