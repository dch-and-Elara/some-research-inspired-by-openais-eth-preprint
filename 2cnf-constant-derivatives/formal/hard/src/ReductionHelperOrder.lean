import ReductionNumbering

set_option autoImplicit false

open CNFTrace CNFCompiler

namespace WidthPaper.ReductionComplete

open FinalTail FinalEmitter Emitter

/-- The actual helper order is obtained from the numeric private-site
list. All typed vertices are used, including the padding vertices. -/
theorem actualHelperOrder {I : Type} [Fintype I] [DecidableEq I] (c : Checked I)
    {a m : Nat} (hlen : (helperIds a m).length = FirstCount c)
    (h : 3*m ≤ a) (e : PaddedVertex c ≃ Fin a) (rank : I ≃ Fin m)
    (ep : ∀ i, (e (rawPublic c i)).val = 3*(rank i).val) :
    ∃ order : Helpers c ≃ Fin (FirstCount c), ∀ (i : Fin (FirstCount c)),
      (e ((layout c order).symm (.inl i))).val =
        helperNumber a m ((finCongr hlen).symm i) := by
  let decomp := (layout c (Fintype.equivFin (Helpers c))).symm
  let b := (decomp.trans e).trans (helperPublicNumber h).symm
  have publ (i : I) : b (.inr i) = .inr (rank i) := by
    have hd : decomp (.inr i) = rawPublic c i :=
      (Equiv.symm_apply_eq _).mpr (layout_public c _ i).symm
    apply (helperPublicNumber h).injective
    change helperPublicNumber h ((helperPublicNumber h).symm (e (decomp (.inr i)))) = _
    rw [Equiv.apply_symm_apply]
    apply Fin.ext
    exact (congrArg (fun x => (e x).val) hd).trans (ep i)
  have priv (i : Fin (FirstCount c)) :
      ∃ j, b (.inl i) = .inl j := by
    cases he : b (.inl i) with
    | inl x => exact ⟨x,rfl⟩
    | inr x =>
      have eq := b.injective (he.trans ((publ (rank.symm x)).trans
        (congrArg Sum.inr (rank.apply_symm_apply x))).symm)
      exact Sum.noConfusion eq
  let f (i : Fin (FirstCount c)) := Classical.choose (priv i)
  have spec (i : Fin (FirstCount c)) : b (.inl i) = .inl (f i) := Classical.choose_spec (priv i)
  have fi : Function.Injective f := by
    intro i j eq
    have hb := b.injective ((spec i).trans ((congrArg Sum.inl eq).trans (spec j).symm))
    exact Sum.inl.inj hb
  have fs : Function.Surjective f := by
    intro j
    obtain ⟨i,hi⟩ := b.surjective (.inl j)
    cases i with
    | inl x => exact ⟨x,Sum.inl.inj ((spec x).symm.trans hi)⟩
    | inr x => rw [publ] at hi; cases hi
  let initial := Fintype.equivFin (Helpers c)
  let order := initial.trans ((Equiv.ofBijective f ⟨fi,fs⟩).trans (finCongr hlen))
  refine ⟨order,?_⟩
  intro i
  let u := order.symm i
  have hb : b (.inl (initial u)) = .inl ((finCongr hlen).symm i) := by
    rw [spec]
    congr 1
    change (Equiv.ofBijective f ⟨fi,fs⟩) (initial u) = _
    apply (finCongr hlen).injective
    change order u = _
    simp [u]
  have bb := congrArg (helperPublicNumber h) hb
  change helperPublicNumber h ((helperPublicNumber h).symm (e (decomp (.inl (initial u))))) = _ at bb
  rw [Equiv.apply_symm_apply] at bb
  have h₁ : decomp (.inl (initial u)) = rawPrivate c u := by
    apply (layout c initial).injective
    rw [Equiv.apply_symm_apply,layout_private]
  have h₂ : (layout c order).symm (.inl i) = rawPrivate c u := by
    apply (layout c order).injective
    rw [Equiv.apply_symm_apply,layout_private]
    simp [u]
  rw [h₂,← h₁,bb]
  rfl

#print axioms actualHelperOrder

end WidthPaper.ReductionComplete


