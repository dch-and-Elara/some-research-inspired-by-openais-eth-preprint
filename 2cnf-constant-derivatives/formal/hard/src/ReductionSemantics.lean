import ReductionDecodedGraph

set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace WidthPaper.ReductionComplete

open Finset CNFTrace CNFCompiler CrownCompose Emitter FinalTail FinalEmitter

open private WidthPaper.Emitter.finiteGraph from FunctionalEmitter in
theorem checked_schedule_semantics {I : Type} [Fintype I] [DecidableEq I] (c : Checked I)
    (rank : I → Nat) (m : Nat) (hr : Function.Injective rank) (hm : ∀ i, rank i < m)
    (hc : Fintype.card I = m) {s : SAT3} {z : Bool} {n : Nat}
    (h : positiveInput s z = .nontrivial n (numberSchedule rank m (c.result,c.table)))
    {x : PathInstance} (hx : checkedEmitter s z false = some x) :
    open Classical in
    ∃ order : Helpers c ≃ Fin (FirstCount c),
      let p := payloadSize z n
      let q := payloadSize z (2*FirstCount c+n)
      let e := Equiv.sumAssoc (Fin (FirstCount c)) I (Fin p)
      let G := relabelEdges e.toEmbedding (sumEdges (normalGraph c order) (payloadEdges z n))
      let F := compressedFor G (payloadEdges z (2*FirstCount c+n))
      (∃ number : Out (FirstCount c) (I ⊕ Fin p) q ≃ Fin x.n,
        Presents (fun i => (number i).val) F (x.clauses.map rawPair)) ∧
      (x.yes (if z then 0 else 1) ↔ Crown.BoundedDerivative (Crown.truth F) (if z then 0 else 1) x.budget) := by
  classical
  obtain ⟨f,hf,hmaps⟩ := actual_finite_gateCNF c rank m hr hm
  have hlen : (typedRowList c).length = f.length := by
    simpa only [List.length_map] using (congrArg List.length hmaps).symm
  have hp := emitPositive_tail h
  have hw : (numberSchedule rank m (c.result,c.table)).inputs +
      (numberSchedule rank m (c.result,c.table)).gates.size = m+c.table.length := by simp [numberSchedule]
  rw [hw,hf,Option.map_some,rawLayoutOf_eq,tail_exact] at hp
  have hdec : (tailFields (rawLayoutOf (triangleInstance f 0)) m n z).toInstance = some x := by
    have ht := checked_positive_functional hx
    simpa only [emitFunctional,hp,Option.bind_some,if_false] using ht
  obtain ⟨order,number,hnum⟩ := decoded_two_crowns c rank m hr hm hc f hmaps hlen n z x hdec
  exact ⟨order,⟨number,hnum⟩,presents_decision x number _ (checkedEmitter_sound hx).2.2 _ hnum⟩

theorem positive_actual_sat (s : SAT3) (z : Bool) {x : PathInstance}
    (hx : checkedEmitter (CanonicalTrace.prune s) z false = some x) :
    x.yes (if z then 0 else 1) ↔ SAT3Language s.word := by
  classical
  by_cases hl : live (CanonicalTrace.source s)
  · let p := CanonicalTrace.source s
    obtain ⟨can,hcan,_,hk⟩ := encoded_crown_dimensions s z hl
    have eq : x = can := Option.some.inj ((checked_positive_functional hx).symm.trans hcan)
    subst can
    suffices h : x.yes (if z then 0 else 1) ↔ p.yes from
      h.trans ((source_yes s).trans (sat3_language_encoded s).symm)
    cases z
    · let c := OneChecked p hl
      obtain ⟨order,_,sem⟩ := checked_schedule_semantics c publicRankOne (2*p.n+addressWidth p)
        publicRankOne_injective publicRankOne_bound (publicCardOne ..)
        (CanonicalTrace.actual_positive_inputs s hl).1 hx
      simp only [if_false,Bool.false_eq_true] at sem ⊢
      rw [hk] at sem
      have G : relabelEdges (Equiv.sumAssoc (Fin (FirstCount c)) _ (Fin 1)).toEmbedding
          (sumEdges (normalGraph c order) (∅ : Finset (Fin 1 × Fin 1))) = oneBase c order := by
        simp only [sumEdges,Finset.map_empty,union_empty,oneBase,relabelEdges,Finset.map_map]
        congr 1
      change (x.yes 1 ↔ Crown.BoundedDerivative (Crown.truth (compressedFor
        (relabelEdges (Equiv.sumAssoc (Fin (FirstCount c)) _ (Fin 1)).toEmbedding
          (sumEdges (normalGraph c order) (∅ : Finset (Fin 1 × Fin 1))))
        (∅ : Finset (Fin 1 × Fin 1)))) 1 ((hardOutput p false hl).threshold)) at sem
      rw [G,← one_crown_is_compressedFor (oneBase c order) (oneBase_distinct c order)] at sem
      exact sem.trans (emitted_one_iff p hl order)
    · let c := ZeroChecked p hl
      obtain ⟨order,_,sem⟩ := checked_schedule_semantics c publicRankZero (2*p.n+addressWidth p+1)
        publicRankZero_injective publicRankZero_bound (publicCardZero ..)
        (CanonicalTrace.actual_positive_inputs s hl).2 hx
      simp only [if_true] at sem ⊢
      rw [hk] at sem
      simp only [payloadSize,payloadEdges,if_true] at sem
      change (x.yes 0 ↔ Crown.BoundedDerivative
        (Crown.truth (compressedFor (zeroBase c order p.n) (pathEdges (3*zeroFirstBudget p hl+1))))
        0 (zeroBudget p hl)) at sem
      rw [← zero_crown_is_compressedFor] at sem
      exact sem.trans (emitted_zero_iff p hl order)
  · obtain ⟨b,hb⟩ := fixed_input_when_not_live s z hl
    exact checked_fixed_decision hb hx

/-- Both targets for the actual positive reduction on canonical words. -/
theorem positive_sat3_semantics (s : SAT3) (z : Bool) :
    ∃ x : PathInstance, CanonicalTrace.emitWord s.word z false = some x.word ∧
      x.ValidPath ∧ x.Positive ∧ x.UnitFree ∧ x.width ≤ widthBound s.word ∧
      (x.yes (if z then 0 else 1) ↔ SAT3Language s.word) := by
  obtain ⟨x,hx,_,he,hv,hp,hu,hw⟩ := positive_checked_all s z
  exact ⟨x,he,hv,hp,hu,hw,positive_actual_sat s z hx⟩

/-- Both targets and each fixed girth threshold for the actual signed
reduction on canonical words. -/
theorem signed_sat3_semantics (s : SAT3) (z : Bool) (g : Nat) :
    ∃ x : PathInstance, canonicalWord s.word z true g = some x.word ∧
      x.ValidPath ∧ x.UnitFree ∧ x.Bipartite ∧ x.ReadAtMost 3 ∧
      (∀ i, (SignedLift.polarityIds false x.clauses).count i = 1 ∧
        (SignedLift.polarityIds true x.clauses).count i ≤ 2) ∧
      SignedLift.numericGirth x g ∧ x.width ≤ 2*(widthBound s.word+1) ∧
      (x.yes (if z then 0 else 1) ↔ SAT3Language s.word) := by
  obtain ⟨old,x,ho,he,_,path,u,bi,rd,sign,gr,hw,sem⟩ := signed_checked_all s z g
  exact ⟨x,by simp [canonicalWord,he],path,u,bi,rd,sign,gr,hw,sem.trans (positive_actual_sat s z ho)⟩

theorem canonical_semantics_all_words (w : Word) (z signed : Bool) (g : Nat) :
    acceptedWord w z signed g ↔ SAT3Language w := by
  cases h : readCanonical w with
  | none =>
    exact iff_of_false (acceptedWord_invalid h z signed g) (canonicalWord_invalid h z signed g).2
  | some s =>
    have he := readCanonical_sound h
    subst w
    rw [sat3_language_encoded]
    unfold acceptedWord
    cases signed
    · obtain ⟨x,hx,_,_,_,_,_,_⟩ := positive_checked_all s z
      have hinst : canonicalInstance s.word z false g = some x := by
        simp [canonicalInstance,readCanonical_encoded,SignedWord.compile,hx]
      simp only [hinst,Option.some.injEq,exists_eq_left']
      exact (positive_actual_sat s z hx).trans (sat3_language_encoded _)
    · obtain ⟨old,x,ho,hi,_,_,_,_,_,_,_,_,sem⟩ := signed_checked_all s z g
      simp only [hi,Option.some.injEq,exists_eq_left']
      exact (sem.trans (positive_actual_sat s z ho)).trans (sat3_language_encoded _)

#print axioms checked_schedule_semantics
#print axioms positive_sat3_semantics
#print axioms signed_sat3_semantics
#print axioms canonical_semantics_all_words

end WidthPaper.ReductionComplete



