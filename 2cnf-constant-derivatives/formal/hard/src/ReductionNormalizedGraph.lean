import ReductionLayers

set_option autoImplicit false

namespace WidthPaper.ReductionComplete

open Finset CNFTrace CNFCompiler CrownCompose Emitter FinalTail FinalEmitter

theorem presents_withNumber {A B : Type} (e : A ≃ B)
    (E : Finset (A × A)) (es : List RawEdge) (n : B → Nat) :
    Presents n (relabelEdges e.toEmbedding E) es ↔ Presents (n ∘ e) E es := by
  constructor
  · intro h b
    rw [h]
    constructor
    · rintro ⟨_,hm,he⟩
      obtain ⟨⟨u,v⟩,hE,rfl⟩ := mem_map.mp hm
      exact ⟨(u,v),hE,he⟩
    · rintro ⟨⟨u,v⟩,hm,rfl⟩
      exact ⟨(e u,e v),mem_map.mpr ⟨_,hm,rfl⟩,rfl⟩
  · exact presents_relabel e n E es

/-- The normalized old vertices can use the exact helper-index order
and the numeric input register ranking. -/
theorem normal_presents {I : Type} [Fintype I] [DecidableEq I] (c : Checked I)
    {a m : Nat} (rank : I ≃ Fin m) (num : PaddedVertex c ≃ Fin a) (ha : 3*m ≤ a) (hd : (helperIds a m).length = FirstCount c)
    (ep : ∀ i, (num (rawPublic c i)).val = 3*(rank i).val)
    (es : List RawEdge) (he : Presents (fun i => (num i).val) (rawGraph c) es) :
    ∃ order : Helpers c ≃ Fin (FirstCount c),
      Presents (fun v : NormalVertex c => (helperPublicNumber ha
        ((Equiv.sumCongr (finCongr hd).symm rank) v)).val) (normalGraph c order) es := by
  obtain ⟨order,horder⟩ := actualHelperOrder c hd ha num rank ep
  let en := Equiv.sumCongr (finCongr hd).symm rank
  refine ⟨order,?_⟩
  rw [normalGraph]
  apply (presents_withNumber (layout c order) _ _ _).mpr
  apply (presents_congr (f := fun i => (num i).val) (g := fun i =>
      (helperPublicNumber ha (en (layout c order i))).val) _ _ _).mp he
  intro x
  obtain ⟨v,rfl⟩ := (layout c order).symm.surjective x
  dsimp only
  rw [Equiv.apply_symm_apply]
  cases v with
  | inl i => exact horder i
  | inr i =>
    have hs : (layout c order).symm (.inr i) = rawPublic c i := by
      apply (layout c order).injective
      rw [Equiv.apply_symm_apply,layout_public]
    exact (congrArg (fun x => (num x).val) hs).trans (ep i)

theorem padded_presents {I : Type} [Fintype I] [DecidableEq I] (c : Checked I)
    (rank : I → Nat) (m : Nat) (hr : Function.Injective rank) (hm : ∀ i, rank i < m)
    (hc : Fintype.card I = m) (f : WireCNF (m+c.table.length))
    (hf : f.map (fun lits => (lits.map rawLiteral).toFinset) =
      (typedRowList c).map (numberedClause c rank m))
    (hl : (typedRowList c).length = f.length) :
    let g := rawLayoutOf (triangleInstance f 0)
    Presents (fun i => (paddedNumber c rank m hr hm hc hl i).val)
      (rawGraph c) (g.edges.toList ++
        ((pathPairs g.n (padding g m)).map fun (u,v) => positiveEdge u v)) := by
  dsimp only
  let g := rawLayoutOf (triangleInstance f 0)
  have hp : padding g m = padCount (Fintype.card (GateHidden c)) := by
    rw [padding_eq]
    exact congrArg padCount (actual_prefix_dimensions c rank m hr hm hc f hl).1
  rw [hp,rawGraph]
  have h := presents_join (triangle_presents c rank m hr hm hc f hf hl)
    (presents_path g.n (padCount (Fintype.card (GateHidden c))))
  apply (presents_congr (f := fun i => (paddedNumber c rank m hr hm hc hl i).val) (g := _) ?_ _ _).mpr h
  intro i
  cases i <;> rfl

#print axioms normal_presents
#print axioms padded_presents

end WidthPaper.ReductionComplete


