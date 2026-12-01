import ReductionEmitter
import ReductionRawEntry

set_option autoImplicit false

namespace WidthPaper.ReductionComplete

open Emitter FinalTail SignedLift

/-- All canonical inputs produce the actual signed instance and satisfy
both occurrence restrictions and the requested girth. -/
theorem signed_checked_all (s : SAT3) (z : Bool) (g : Nat) :
    ∃ old x : PathInstance,
      checkedEmitter (CanonicalTrace.prune s) z false = some old ∧
      canonicalInstance s.word z true g = some x ∧
      SignedWord.emitWire s.word z true g = some (pathWire x) ∧
      x.ValidPath ∧ x.UnitFree ∧ x.Bipartite ∧ x.ReadAtMost 3 ∧
      (∀ i, (polarityIds false x.clauses).count i = 1 ∧ (polarityIds true x.clauses).count i ≤ 2) ∧
      numericGirth x g ∧ x.width ≤ 2*(widthBound s.word+1) ∧
      (x.yes (if z then 0 else 1) ↔ old.yes (if z then 0 else 1)) := by
  obtain ⟨old,ho,hne,_,_,_,_,hw⟩ := positive_checked_all s z
  let cert := checkedEmitter_sound ho
  let x := liftNumbered old cert.1 cert.2.1 hne g z
  have parsed : readSAT3 s.word = some (s,[]) := by simpa using readSAT3_encoded s []
  have hi := SignedWord.signed_instance_exact parsed z ho hne g
  have he : canonicalInstance s.word z true g = some x := by
    have hh := SignedWord.instanceOf_encoded s z true g
    rw [hh] at hi
    simpa [canonicalInstance,readCanonical_encoded,x,liftNumbered] using hi
  obtain ⟨_,wire,path,u,bi,rd,width,sign,gr,yes⟩ := SignedWord.signed_word_exact parsed z ho hne g
  exact ⟨old,x,ho,he,wire,path,u,bi,rd,sign,gr,width.trans (by omega),yes⟩

theorem checked_fixed_decision {s : SAT3} {z b : Bool} {x : PathInstance}
    (hf : positiveInput (CanonicalTrace.prune s) z = .fixed b)
    (hx : checkedEmitter (CanonicalTrace.prune s) z false = some x) :
    x.yes (if z then 0 else 1) ↔ SAT3Language s.word := by
  have eq := Option.some.inj ((checked_positive_functional hx).symm.trans (functional_from_fixed hf))
  subst x
  exact fixed_input_decision hf

/-- For both routes and targets, semantic rejection of a noncanonical
word follows from the same validation used by the raw entry. -/
theorem acceptedWord_invalid {w : Word} (invalid : readCanonical w = none)
    (z signed : Bool) (g : Nat) :
    ¬ acceptedWord w z signed g := by
  simp [acceptedWord,canonicalInstance,invalid]

#print axioms signed_checked_all
#print axioms checked_fixed_decision
#print axioms acceptedWord_invalid

end WidthPaper.ReductionComplete

