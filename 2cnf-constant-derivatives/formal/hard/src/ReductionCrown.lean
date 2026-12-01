import ReductionTailAddress

set_option autoImplicit false

namespace WidthPaper.ReductionComplete

open Finset CNFTrace CNFCompiler CrownCompose Emitter FinalTail FinalEmitter

/-- Write the second crown over a contiguous old block. The numeric
exclusion is exactly the mate carried by the specified embedding. -/
theorem presents_crown {A H : Type} [Fintype A] [Fintype H] [DecidableEq A] [DecidableEq H]
    {top r : Nat} (old : A ≃ Fin top) (marks : H ≃ Fin r) (mate : H ↪ A)
    (start : Nat) (hc : ∀ i, (old (mate i)).val = start+(marks i).val)
    (E : Finset (A × A)) (es : List RawEdge)
    (he : Presents (fun i => (old i).val) E es) :
    Presents (Sum.elim (fun i => (old i).val) (fun i => top+(marks i).val))
      (Crown.edges mate E) (es ++ outerEdges start top r) := by
  intro e
  rw [List.mem_append,he,mem_outerEdges]
  constructor
  · rintro (⟨⟨u,v⟩,hu,rfl⟩ | ⟨i,hi,j,hj,ne,rfl⟩)
    · exact ⟨(.inl u,.inl v),by simp [Crown.edges,hu],rfl⟩
    · let u := old.symm ⟨j,hj⟩
      let v := marks.symm ⟨i,hi⟩
      have hu : (old u).val = j := by simp [u]
      have hv : (marks v).val = i := by simp [v]
      have hne : u ≠ mate v := by
        intro eq
        exact ne (by rw [← hu,← hv,eq,hc])
      refine ⟨(.inl u,.inr v),by simp [Crown.edges,hne],?_⟩
      change positiveEdge (old u).val (top+(marks v).val) = _
      rw [hu,hv]
  · rintro ⟨⟨u|u,v|v⟩,h,rfl⟩
    · exact Or.inl ⟨(u,v),by simpa [Crown.edges] using h,rfl⟩
    · right
      have hh : u ≠ mate v := by simpa [Crown.edges] using h
      refine ⟨(marks v).val,(marks v).isLt,(old u).val,(old u).isLt,?_ ,rfl⟩
      intro eq
      exact hh (old.injective (Fin.ext (eq.trans (hc v).symm)))
    · simp [Crown.edges] at h
    · simp [Crown.edges] at h

/-- Transfer the real clause evaluation through a graph numbering.
It counts exactly the same derivative values at every boundary. -/
theorem presents_decision {A : Type} [Fintype A] [DecidableEq A]
    (x : PathInstance) (num : A ≃ Fin x.n)
    (E : Finset (A × A)) (p : x.Positive) (c : ZMod 2)
    (h : Presents (fun i => (num i).val) E (x.clauses.map rawPair)) :
    x.yes c ↔ Crown.BoundedDerivative (Crown.truth E) c x.budget := by
  let es := (relabelEdges num.toEmbedding E).toList
  let y := formulaInstance (Equiv.refl (Fin x.n)) (CopyParity.CNF.originalClauses (clausePorts es))
    x.budget []
  have he (a : Fin x.n → Bool) : x.eval a = y.eval a := by
    have hx := positive_eval_transfer x num E h p a
    have hw := formulaInstance_eval (Equiv.refl (Fin x.n))
      (CopyParity.CNF.originalClauses (clausePorts es)) x.budget [] a
    have hset : es.toFinset = relabelEdges num.toEmbedding E := by simp [es]
    have ht := CNFLayout.original_truth es.toFinset (clausePorts es) (own_clausePorts es) a
    have hy : y.eval a = true ↔ Crown.Satisfies (relabelEdges num.toEmbedding E) (CNFCompiler.trueSet a) := by
      have hi := congrArg (fun z : ZMod 2 => z = 1) ht
      change (CopyParity.CNF.indicator (CopyParity.CNF.originalClauses (clausePorts es)) a = 1) =
        (Crown.truth es.toFinset (CNFCompiler.trueSet a) = 1) at hi
      have hiff : _ ↔ _ := Iff.of_eq hi
      have ho : CopyParity.CNF.Satisfies (CopyParity.CNF.originalClauses (clausePorts es)) a ↔
          Crown.Satisfies es.toFinset (CNFCompiler.trueSet a) := by
        classical
        simpa [CopyParity.CNF.indicator,Crown.truth,Crown.bit] using hiff
      rw [hset] at ho
      exact hw.trans ho
    cases ex : x.eval a <;> cases ey : y.eval a <;> simp_all
  have rel : x.yes c ↔ y.yes c := yes_of_eval_congr (x := x) (y := y) rfl rfl (by
    intro a
    exact he a) c
  refine rel.trans ?_
  change (formulaInstance (Equiv.refl (Fin x.n))
    (CopyParity.CNF.originalClauses (clausePorts es)) x.budget []).yes c ↔ _
  rw [formulaInstance_yes]
  have ht := original_formula_yes _ _ (own_clausePorts es) x.budget c
  have hs : es.toFinset = relabelEdges num.toEmbedding E := by simp [es]
  rw [hs] at ht
  exact ht.trans (bcd_relabel num E c x.budget)

#print axioms presents_crown
#print axioms presents_decision

end WidthPaper.ReductionComplete



