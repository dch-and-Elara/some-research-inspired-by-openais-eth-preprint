import TailBounds
import TailEntry
import CanonicalEmitterIntegration
import CanonicalEasy

namespace WidthPaper.FinalTail

open Emitter

def rawLayoutOf (x : PathInstance) : RawLayout :=
  ⟨x.n,(x.clauses.map rawPair).toArray,(x.bags.map (List.map Fin.val)).toArray,x.budget⟩

open private WidthPaper.Emitter.RawLayout.ofInstance from FunctionalEmitter in
theorem rawLayoutOf_eq (x : PathInstance) : WidthPaper.Emitter.RawLayout.ofInstance x = rawLayoutOf x := rfl

private theorem checked_positive_raw {s : SAT3} {z : Bool} {x : PathInstance}
    (h : checkedEmitter s z false = some x) :
    ∃ g, emitPositive s z = some g ∧ g.toInstance = some x := by
  unfold checkedEmitter at h
  cases he : emitFunctional s z false with
  | none => simp [he] at h
  | some y =>
    have hy : y = x := by
      have h' : (checkPath y = true ∧ checkPositive y = true) ∧ y = x := by
        simpa [he] using h
      exact h'.2
    unfold emitFunctional at he
    cases hr : emitPositive s z with
    | none => simp [hr] at he
    | some g => exact ⟨g,rfl,by simpa [hr,hy] using he⟩

theorem checked_positive_functional {s : SAT3} {z : Bool} {x : PathInstance}
    (h : checkedEmitter s z false = some x) : emitFunctional s z false = some x := by
  obtain ⟨g,hg,hx⟩ := checked_positive_raw h
  simp [emitFunctional,hg,hx]

open private WidthPaper.Emitter.finiteGraph WidthPaper.Emitter.RawLayout.ofInstance from FunctionalEmitter in
theorem functional_tail {s : SAT3} {z : Bool} {n : Nat} {net : ScheduledNet}
    (h : positiveInput s z = .nontrivial n net)
    {f : WireCNF (net.inputs+net.gates.size)}
    (hf : WidthPaper.Emitter.finiteGraph (net.inputs+net.gates.size)
      (FinalEmitter.scheduledRawRows net) = some f) :
    let g := tailFields (rawLayoutOf (triangleInstance f 0)) net.inputs n z
    emitPositive s z = some g ∧
    ∃ x, emitFunctional s z false = some x ∧ x.word = fieldsEncode (rawFields g) ∧
      pathWire x = fieldsWire (rawFields g) := by
  dsimp only
  have hp := emitPositive_tail h
  rw [hf,Option.map_some,rawLayoutOf_eq,tail_exact] at hp
  let b := rawLayoutOf (triangleInstance f 0)
  let g := tailFields b net.inputs n z
  have hn : 3*net.inputs ≤ b.n := by
    change 3*net.inputs ≤ 3*(net.inputs+net.gates.size+f.length)
    omega
  obtain ⟨x,hx⟩ := bounded_decode g (tail_bounded _ _ _ _ (raw_of_instance_bounded _) hn)
  exact ⟨hp,x,by simp [emitFunctional,hp]; exact hx,decoded_word hx⟩

open private WidthPaper.Emitter.finiteGraph WidthPaper.Emitter.RawLayout.ofInstance from FunctionalEmitter in
/-- Every successful checked word of the actual hard branch serializes
the explicit computed two-crown fields, with the real primitive cost of
the final serializer. The success hypothesis is on the existing entry. -/
theorem emitted_word_tail {s : SAT3} {z : Bool} {n : Nat} {net : ScheduledNet} {out : Word}
    (h : positiveInput (CanonicalTrace.prune s) z = .nontrivial n net)
    (hw : CanonicalTrace.emitWord s.word z false = some out) :
    ∃ f : WireCNF (net.inputs+net.gates.size),
      WidthPaper.Emitter.finiteGraph (net.inputs+net.gates.size) (FinalEmitter.scheduledRawRows net) = some f ∧
      let g := tailFields (rawLayoutOf (triangleInstance f 0)) net.inputs n z
      out = fieldsEncode (rawFields g) ∧
      ∃ t ≤ 6*out.length+2, (Program.primitive serializer).Runs (fieldsWire (rawFields g)) t out := by
  rw [CanonicalTrace.emitWord_encoded] at hw
  cases hx : checkedEmitter (CanonicalTrace.prune s) z false with
  | none => simp [hx] at hw
  | some x =>
    have he : x.word = out := by simpa [hx] using hw
    obtain ⟨g,hg,hg'⟩ := checked_positive_raw hx
    rw [emitPositive_tail h] at hg
    cases hF : WidthPaper.Emitter.finiteGraph (net.inputs+net.gates.size)
      (FinalEmitter.scheduledRawRows net) with
    | none => simp [hF] at hg
    | some f =>
      rw [hF,Option.map_some,Option.some.injEq,rawLayoutOf_eq,tail_exact] at hg
      subst g
      refine ⟨f,rfl,?_⟩
      dsimp only
      obtain ⟨hword,hwire⟩ := decoded_word hg'
      obtain ⟨t,ht,hr⟩ := path_serializer x
      rw [hwire,he] at hr
      exact ⟨he.symm.trans hword,t,by simpa [he] using ht,hr⟩

theorem checked_of_functional {s : SAT3} {z : Bool} {x : PathInstance}
    (h : emitFunctional s z false = some x) :
    checkedEmitter s z false =
      if (checkPath x && checkPositive x) = true then some x else none := by
  unfold checkedEmitter
  rw [h]
  rfl

open private WidthPaper.Emitter.finiteGraph from FunctionalEmitter in
/-- Exact field and word relation including the validator's rejection
branch, without a hypothesis that the checked entry succeeds. -/
theorem checked_word_fields {s : SAT3} {z : Bool} {n : Nat} {net : ScheduledNet}
    (h : positiveInput (CanonicalTrace.prune s) z = .nontrivial n net)
    {f : WireCNF (net.inputs+net.gates.size)}
    (hf : WidthPaper.Emitter.finiteGraph (net.inputs+net.gates.size)
      (FinalEmitter.scheduledRawRows net) = some f) :
    ∃ x : PathInstance,
      let g := tailFields (rawLayoutOf (triangleInstance f 0)) net.inputs n z
      emitFunctional (CanonicalTrace.prune s) z false = some x ∧
      x.word = fieldsEncode (rawFields g) ∧
      CanonicalTrace.emitWord s.word z false =
        if (checkPath x && checkPositive x) = true then some (fieldsEncode (rawFields g)) else none := by
  obtain ⟨_,x,hx,hword,_⟩ := functional_tail h hf
  refine ⟨x,hx,hword,?_⟩
  rw [CanonicalTrace.emitWord_encoded,checked_of_functional hx]
  split <;> simp [hword]

open private WidthPaper.Emitter.RawLayout.ofInstance from FunctionalEmitter in
theorem fixed_word_fields {s : SAT3} {z b : Bool}
    (h : positiveInput (CanonicalTrace.prune s) z = .fixed b) :
    CanonicalTrace.emitWord s.word z false = some (fixedInstance z b).word := by
  have hs : emitPositive (CanonicalTrace.prune s) z =
      some (WidthPaper.Emitter.RawLayout.ofInstance (fixedInstance z b)) := by
    unfold emitPositive
    rw [h]
    rfl
  have hx : (WidthPaper.Emitter.RawLayout.ofInstance (fixedInstance z b)).toInstance =
      some (fixedInstance z b) := by cases z <;> cases b <;> rfl
  have hc : (checkPath (fixedInstance z b) && checkPositive (fixedInstance z b)) = true := by
    cases z <;> cases b <;> decide
  have hf : emitFunctional (CanonicalTrace.prune s) z false = some (fixedInstance z b) := by
    simp [emitFunctional,hs,hx]
  rw [CanonicalTrace.emitWord_encoded,checked_of_functional hf,if_pos hc]
  rfl

/-- The raw zero/one-clause input case reaches the actual checked word
on the existing primitive machine with a linear clock. The numeric
declaration header is unrestricted. -/
theorem small_word_machine (s : SAT3) (z : Bool) (small : s.clauses.length ≤ 1) :
    let x := fixedInstance z (easyAnswer s.clauses)
    CanonicalTrace.emitWord s.word z false = some x.word ∧
    (x.yes (if z then 0 else 1) ↔ SAT3Language s.word) ∧
    ∃ t ≤ s.word.length+204, (Program.primitive (easyPrimitive z)).Runs s.word t x.word := by
  let p := CanonicalTrace.source s
  have len : p.clauses.length = (CNFTrace.normalized s).length := by
    simp [p,CanonicalTrace.source,canonicalDense,CanonicalTrace.prune]
  have normLen : (CNFTrace.normalized p).length ≤ 1 :=
    (CanonicalTrace.normalized_length p).trans
      (len.le.trans ((CanonicalTrace.normalized_length s).trans small))
  have srcAnswer : easyAnswer s.clauses = true ↔ p.yes :=
    (easy_iff_sat s small).trans (FinalEmitter.source_yes s).symm
  have hinput : positiveInput (CanonicalTrace.prune s) z = .fixed (easyAnswer s.clauses) := by
    change (if [] ∈ CNFTrace.normalized p then PositiveInput.fixed false else
      if h : 1 < (CNFTrace.normalized p).length then
        PositiveInput.nontrivial p.n (scheduledNet p z (Nat.zero_lt_of_lt h))
      else PositiveInput.fixed true) = _
    by_cases he : [] ∈ CNFTrace.normalized p
    · have ha : easyAnswer s.clauses = false := by
        cases eq : easyAnswer s.clauses
        · rfl
        · exact (CNFTrace.empty_clause_no p he (srcAnswer.mp eq)).elim
      simp [he,ha]
    · have ha := srcAnswer.mpr (CNFTrace.at_most_one_yes p he normLen)
      simp [he,not_lt_of_ge normLen,ha]
  obtain ⟨_,_,_,hy,hr⟩ := FinalEmitter.raw_small_word s z small
  exact ⟨fixed_word_fields hinput,hy.trans (sat3_language_encoded s).symm,hr⟩

#print axioms small_word_machine
#print axioms checked_word_fields
#print axioms fixed_word_fields
#print axioms functional_tail
#print axioms emitted_word_tail

end WidthPaper.FinalTail
