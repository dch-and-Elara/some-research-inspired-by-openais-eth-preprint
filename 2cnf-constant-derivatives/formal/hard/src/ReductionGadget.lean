import ReductionRectMembers
import ReductionCrown

set_option autoImplicit false

namespace WidthPaper.ReductionComplete

open Finset CNFTrace CNFCompiler CrownCompose Emitter FinalTail FinalEmitter

noncomputable def boundaryAddress {a m p : Nat} (h : 3*m ≤ a) :
    CrownGadget.CrownVertex (helperIds a m).length (Fin m ⊕ Fin p) ≃
      Fin (a+p+(helperIds a m).length) :=
  (Equiv.sumComm _ _).trans ((Equiv.sumCongr (baseAddress h) (Equiv.refl _)).trans finSumFinEquiv)

noncomputable def firstAddress {a m p : Nat} (h : 3*m ≤ a) :
    Vert (helperIds a m).length (Fin m ⊕ Fin p) ≃
      Fin (a+p+(helperIds a m).length+guardCount (helperIds a m).length) :=
  (Equiv.sumCongr (boundaryAddress h) (slotNumber _)).trans finSumFinEquiv

theorem firstAddress_old {a m p : Nat} (h : 3*m ≤ a)
    (u : CrownGadget.CrownVertex (helperIds a m).length (Fin m ⊕ Fin p)) :
    (firstAddress h (.inl u)).val =
      Sum.elim (fun i => a+p+i.val) (fun i => (baseAddress h i).val) u := by
  cases u <;> rfl

theorem firstAddress_slot {a m p : Nat} (h : 3*m ≤ a)
    (q : Rect (helperIds a m).length) (j : Fin 3) :
    (firstAddress (p := p) h (.inr (q,j))).val =
      a+p+(helperIds a m).length+3*(rectNumber _ q).val+j.val := by
  change a+p+(helperIds a m).length+(slotNumber _ (q,j)).val = _
  rw [slotNumber_three]
  omega

noncomputable def firstGadget {m : Nat} {β : Type} [Fintype β] :
    Finset (Vert m β × Vert m β) := by
  classical
  exact univ.filter fun p => CrownGadget.GadgetEdge (CrownGadget.crownRectangles m β) p.1 p.2

theorem gadget_mem {m : Nat} {β : Type} [Fintype β] (u v : Vert m β) :
    (u,v) ∈ firstGadget ↔ CrownGadget.GadgetEdge (CrownGadget.crownRectangles m β) u v := by
  classical
  simp [firstGadget]

theorem compressedBare_eq {m : Nat} {β : Type} [Fintype β] [DecidableEq β]
    (E : Finset (InnerOld m β × InnerOld m β)) :
    open Classical in
    compressedBare E =
      relabelEdges (Function.Embedding.inr.trans Function.Embedding.inl) E ∪ firstGadget := by
  classical
  ext ⟨u,v⟩
  simp only [compressedBare,mem_filter,mem_univ,true_and,mem_compressedEdges,compressedRel,
    mem_union,gadget_mem]
  constructor
  · rintro (⟨a,b,he,ha,hb⟩ | ⟨a,b,he,ha,hb⟩)
    · left
      exact mem_map.mpr ⟨(a,b),he,Prod.ext (Sum.inl.inj ha).symm (Sum.inl.inj hb).symm⟩
    · have ha' := Sum.inl.inj ha
      have hb' := Sum.inl.inj hb
      exact Or.inr (ha'.symm ▸ hb'.symm ▸ he)
  · rintro (he | he)
    · obtain ⟨⟨a,b⟩,hm,he⟩ := mem_map.mp he
      have ha : (Sum.inl (Sum.inr a) : Vert m β) = u := congrArg Prod.fst he
      have hb : (Sum.inl (Sum.inr b) : Vert m β) = v := congrArg Prod.snd he
      exact Or.inl ⟨a,b,hm,congrArg Sum.inl ha.symm,congrArg Sum.inl hb.symm⟩
    · exact Or.inr ⟨u,v,he,rfl,rfl⟩

theorem presents_union {A : Type} [DecidableEq A]
    {E F : Finset (A × A)} {es fs : List RawEdge} {f : A → Nat}
    (h : Presents f E es) (j : Presents f F fs) :
    Presents f (E ∪ F) (es++fs) := by
  intro e
  rw [List.mem_append,h,j]
  simp only [mem_union,or_and_right,exists_or]

theorem presents_embedding {A B : Type} (e : A ↪ B) (f : B → Nat)
    (E : Finset (A × A)) (es : List RawEdge) :
    Presents (f ∘ e) E es → Presents f (relabelEdges e E) es := by
  intro h x
  rw [h]
  constructor
  · rintro ⟨⟨a,b⟩,hm,he⟩
    exact ⟨(e a,e b),Finset.mem_map.mpr ⟨_,hm,rfl⟩,he⟩
  · rintro ⟨_,hm,he⟩
    obtain ⟨⟨a,b⟩,hp,rfl⟩ := Finset.mem_map.mp hm
    exact ⟨(a,b),hp,he⟩

#print axioms compressedBare_eq
#print axioms firstAddress_slot

end WidthPaper.ReductionComplete



