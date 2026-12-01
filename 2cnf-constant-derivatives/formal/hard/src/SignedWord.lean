import NumberedSourceLift
import CanonicalEmitterIntegration

set_option autoImplicit false
set_option quotPrecheck false
set_option linter.unusedSectionVars false

namespace WidthPaper.SignedWord

open SignedLift

/-- Keep the existing positive producer and its actual checks. Replace the
signed dispatch by the verified lift of the returned numbered positive path. -/
def compile (s : SAT3) (zero signed : Bool) (g : Nat) : Option PathInstance :=
  if signed then
    match h : Emitter.checkedEmitter (CanonicalTrace.prune s) zero false with
    | none => none
    | some old =>
      if hne : old.clauses ≠ [] then
        let cert := Emitter.checkedEmitter_sound h
        some (liftNumbered old cert.1 cert.2.1 hne g zero)
      else none
  else Emitter.checkedEmitter (CanonicalTrace.prune s) zero false

def instanceOf (input : Word) (zero signed : Bool) (g : Nat) : Option PathInstance := do
  let (s,tail) ← readSAT3 input
  if tail.isEmpty then compile s zero signed g else none

/-- Raw binary entry with a configurable girth lower bound. -/
def emitWord (input : Word) (zero signed : Bool) (g : Nat) : Option Word :=
  (instanceOf input zero signed g).map PathInstance.word

/-- The literal field stream consumed by the existing bit-level serializer. -/
def emitWire (input : Word) (zero signed : Bool) (g : Nat) : Option Word :=
  (instanceOf input zero signed g).map Emitter.pathWire

theorem instanceOf_decoded {input : Word} {s : SAT3} (parsed : readSAT3 input = some (s,[]))
    (zero signed : Bool) (g : Nat) :
    instanceOf input zero signed g = compile s zero signed g := by
  simp [instanceOf,parsed]

theorem instanceOf_encoded (s : SAT3) (zero signed : Bool) (g : Nat) :
    instanceOf s.word zero signed g = compile s zero signed g :=
  instanceOf_decoded (by simpa only [List.append_nil] using readSAT3_encoded s []) zero signed g

theorem positive_word_unchanged (input : Word) (zero : Bool) (g : Nat) :
    emitWord input zero false g = CanonicalTrace.emitWord input zero false := by
  unfold emitWord instanceOf CanonicalTrace.emitWord
  cases h : readSAT3 input with
  | none => rfl
  | some st =>
    rcases st with ⟨s,tail⟩
    cases tail <;> simp [compile]

/-- Equality of the actual dependent PathInstance, including the entire
ordered numeric clause and bag lists. No graph is reconstructed in the proof. -/
theorem signed_instance_exact {input : Word} {s : SAT3} {old : PathInstance}
    (parsed : readSAT3 input = some (s,[])) (zero : Bool)
    (h : Emitter.checkedEmitter (CanonicalTrace.prune s) zero false = some old)
    (hne : old.clauses ≠ []) (g : Nat) :
    let cert := Emitter.checkedEmitter_sound h
    instanceOf input zero true g = some
      (emitSignedFromBags (oldEdges old) (oldBagsOf old) (oldBagsOf_cover old cert.1)
        (oldEdges_loopless old cert.2.1) (oldEdges_nonempty old hne) (max 3 g) old.budget zero) := by
  rw [instanceOf_decoded parsed]
  unfold compile
  simp only [if_true]
  split
  · rename_i none
    rw [h] at none
    contradiction
  · rename_i x hx
    have eq := Option.some.inj (hx.symm.trans h)
    subst x
    rw [dif_pos hne]
    rfl

theorem signed_word_exact {input : Word} {s : SAT3} {old : PathInstance}
    (parsed : readSAT3 input = some (s,[])) (zero : Bool)
    (h : Emitter.checkedEmitter (CanonicalTrace.prune s) zero false = some old)
    (hne : old.clauses ≠ []) (g : Nat) :
    let cert := Emitter.checkedEmitter_sound h
    let x := liftNumbered old cert.1 cert.2.1 hne g zero
    emitWord input zero true g = some x.word ∧
    emitWire input zero true g = some (Emitter.pathWire x) ∧
    x.ValidPath ∧ x.UnitFree ∧ x.Bipartite ∧ x.ReadAtMost 3 ∧ x.width ≤ 2*(old.width+1) ∧
    (∀ i, (polarityIds false x.clauses).count i=1 ∧ (polarityIds true x.clauses).count i≤2) ∧
    numericGirth x g ∧ (x.yes (if zero then 0 else 1) ↔ old.yes (if zero then 0 else 1)) := by
  let cert := Emitter.checkedEmitter_sound h
  let x := liftNumbered old cert.1 cert.2.1 hne g zero
  have out : instanceOf input zero true g = some x := signed_instance_exact parsed zero h hne g
  obtain ⟨valid,unit,bi,read,width,pol,girth,_,decision⟩ :=
    liftNumbered_exact old cert.1 cert.2.1 hne cert.2.2 g zero
  refine ⟨?_,?_,valid,unit,bi,read,width,pol,girth,decision⟩
  · change emitWord input zero true g = some x.word
    simp [emitWord,out]
  · change emitWire input zero true g = some (Emitter.pathWire x)
    simp [emitWire,out]

theorem signed_word_cost {input : Word} {s : SAT3} {old : PathInstance}
    (parsed : readSAT3 input = some (s,[])) (zero : Bool)
    (h : Emitter.checkedEmitter (CanonicalTrace.prune s) zero false = some old)
    (hne : old.clauses ≠ []) (g : Nat) :
    let cert := Emitter.checkedEmitter_sound h
    let x := liftNumbered old cert.1 cert.2.1 hne g zero
    let q := old.width+1
    let B := fixedStride (max 3 g) *
      maxDegree (ordered (oldEdges old) (oldBagsOf old) (oldBagsOf_cover old cert.1))
    let U := x.n+x.budget+x.clauses.length+x.bags.length+2*q+1
    let D := (4+4*(old.clauses.length+old.n*B)+(old.n*B+old.n+old.clauses.length)*(2*q+2)) *
      (2*(Nat.log 2 U+1)+1)
    emitWord input zero true g = some x.word ∧
    emitWire input zero true g = some (Emitter.pathWire x) ∧ x.word.length ≤ D ∧
    ∃ t ≤ 6*D+2, (Program.primitive Emitter.serializer).Runs (Emitter.pathWire x) t x.word := by
  let cert := Emitter.checkedEmitter_sound h
  have eq := signed_word_exact parsed zero h hne g
  exact ⟨eq.1,eq.2.1,liftNumbered_meter old cert.1 cert.2.1 hne g zero⟩

/-- Physical continuation on this exact field stream. If a front-end machine
has reached that stream on its byte input at step t, the continuation
writes the very word of the raw entry within t + 6|word| + 3 steps. -/
theorem signed_word_pipeline {input wire : Word} {p : Program} {t g : Nat} {zero : Bool}
    (hw : emitWire input zero true g = some wire) (producer : p.Runs input t wire) :
    ∃ word, emitWord input zero true g = some word ∧
      ∃ total ≤ t + 6*word.length+3,
        (Program.then p (.primitive Emitter.serializer)).Runs input total word := by
  cases hs : instanceOf input zero true g with
  | none => simp [emitWire,hs] at hw
  | some x =>
    have hw' : Emitter.pathWire x = wire := by simpa [emitWire,hs] using hw
    have packed : p.Runs input t (Emitter.pathWire x) := by simpa only [hw'] using producer
    obtain ⟨total,bound,run⟩ := Emitter.run_encoded_pipeline packed (Nat.le_refl t)
    exact ⟨x.word,by simp [emitWord,hs],total,by omega,run⟩

end WidthPaper.SignedWord

#print axioms WidthPaper.SignedWord.compile
#print axioms WidthPaper.SignedWord.positive_word_unchanged
#print axioms WidthPaper.SignedWord.signed_instance_exact
#print axioms WidthPaper.SignedWord.signed_word_exact
#print axioms WidthPaper.SignedWord.signed_word_cost
#print axioms WidthPaper.SignedWord.signed_word_pipeline

