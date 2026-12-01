import ReductionFirstPayload

set_option autoImplicit false

namespace WidthPaper.ReductionComplete

open Finset CNFTrace CNFCompiler CrownCompose Emitter FinalTail FinalEmitter

def innerMap {H : Nat} {B C : Type} (b : B ≃ C) : InnerOld H B ≃ InnerOld H C :=
  Equiv.sumCongr (Equiv.refl _) b

def boundaryMap {H : Nat} {B C : Type} (b : B ≃ C) :
    CrownGadget.CrownVertex H B ≃ CrownGadget.CrownVertex H C :=
  Equiv.sumCongr (Equiv.refl (Fin H)) (innerMap b)

def layerMap {H : Nat} {B C : Type} (b : B ≃ C) : Vert H B ≃ Vert H C :=
  Equiv.sumCongr (boundaryMap b) (Equiv.refl (Slots H))

theorem relabel_comp {A B C : Type} (e : A ↪ B) (f : B ↪ C) (E : Finset (A × A)) :
    relabelEdges f (relabelEdges e E) = relabelEdges (e.trans f) E := by
  unfold relabelEdges
  rw [Finset.map_map]
  rfl

theorem relabel_union {A B : Type} [DecidableEq A] [DecidableEq B]
    (e : A ↪ B) (E F : Finset (A × A)) :
    relabelEdges e (E ∪ F) = relabelEdges e E ∪ relabelEdges e F := by
  exact Finset.map_union ..

theorem relabel_disjoint {A B C D : Type} [DecidableEq A] [DecidableEq B]
    [DecidableEq C] [DecidableEq D]
    (e : A ≃ B) (f : C ≃ D) (E : Finset (A × A)) (F : Finset (C × C)) :
    relabelEdges (Equiv.sumCongr e f).toEmbedding (sumEdges E F) =
    sumEdges (relabelEdges e.toEmbedding E) (relabelEdges f.toEmbedding F) := by
  rw [sumEdges,sumEdges,relabel_union]
  congr 1 <;> simp only [relabelEdges,Finset.map_map] <;> rfl

open private CrownGadget.allMarkers CrownGadget.otherOriginals
  CrownGadget.markersAt CrownGadget.auxiliariesAt from Cover in
theorem map_rect_members {H : Nat} {B C : Type} [Fintype B] [Fintype C]
    (b : B ≃ C) (q : Rect H) (v : CrownGadget.CrownVertex H B) :
    ((boundaryMap b v ∈ (CrownGadget.crownRectangles H C q).left) ↔
      v ∈ (CrownGadget.crownRectangles H B q).left) ∧
    ((boundaryMap b v ∈ (CrownGadget.crownRectangles H C q).right) ↔
      v ∈ (CrownGadget.crownRectangles H B q).right) := by
  classical
  rcases v with v | (v | v) <;>
    rcases q with _ | ⟨j,t⟩ <;>
    simp [CrownGadget.crownRectangles,CrownGadget.allMarkers,CrownGadget.otherOriginals,
      CrownGadget.markersAt,CrownGadget.auxiliariesAt,boundaryMap,innerMap]

theorem map_gadget {H : Nat} {B C : Type} [Fintype B] [Fintype C]
    (b : B ≃ C) (u v : Vert H B)
    (h : CrownGadget.GadgetEdge (CrownGadget.crownRectangles H B) u v) :
    CrownGadget.GadgetEdge (CrownGadget.crownRectangles H C) (layerMap b u) (layerMap b v) := by
  cases h with
  | fromLeft i v h => exact .fromLeft i _ ((map_rect_members b i v).1.mpr h)
  | firstLink i => exact .firstLink i
  | secondLink i => exact .secondLink i
  | toRight i v h => exact .toRight i _ ((map_rect_members b i v).2.mpr h)

theorem relabel_gadget {H : Nat} {B C : Type} [Fintype B] [Fintype C] (b : B ≃ C) :
    relabelEdges (layerMap (H := H) b).toEmbedding
      (firstGadget : Finset (Vert H B × Vert H B)) = firstGadget := by
  classical
  ext ⟨u,v⟩
  rw [mem_relabel_equiv,gadget_mem,gadget_mem]
  constructor
  · intro h
    simpa only [Equiv.apply_symm_apply] using
      map_gadget b _ _ h
  · intro h
    have eq : layerMap (H := H) b.symm = (layerMap b).symm := rfl
    rw [← eq]
    exact map_gadget b.symm _ _ h

theorem relabel_compressed {H : Nat} {B C : Type} [Fintype B] [Fintype C]
    [DecidableEq B] [DecidableEq C] (b : B ≃ C)
    (E : Finset (InnerOld H B × InnerOld H B)) :
    relabelEdges (layerMap b).toEmbedding (compressedBare E) =
      compressedBare (relabelEdges (innerMap b).toEmbedding E) := by
  classical
  ext ⟨u,v⟩
  rw [mem_relabel_equiv,compressedBare_eq,compressedBare_eq,mem_union,mem_union]
  have hG :
      ((layerMap b).symm u,(layerMap b).symm v) ∈ firstGadget ↔ (u,v) ∈ firstGadget := by
    rw [← relabel_gadget (H := H) b,mem_relabel_equiv]
  rw [hG]
  have hE :
      ((layerMap b).symm u,(layerMap b).symm v) ∈
        relabelEdges (Function.Embedding.inr.trans Function.Embedding.inl) E ↔
      (u,v) ∈ relabelEdges (Function.Embedding.inr.trans Function.Embedding.inl)
        (relabelEdges (innerMap b).toEmbedding E) := by
    constructor
    · intro h
      obtain ⟨⟨x,y⟩,he,eq⟩ := mem_map.mp h
      have hx := congrArg (layerMap b) (congrArg Prod.fst eq)
      have hy := congrArg (layerMap b) (congrArg Prod.snd eq)
      rw [Equiv.apply_symm_apply] at hx hy
      exact mem_map.mpr ⟨(innerMap b x,innerMap b y),mem_map.mpr ⟨(x,y),he,rfl⟩,Prod.ext hx hy⟩
    · intro h
      obtain ⟨⟨x,y⟩,he,eq⟩ := mem_map.mp h
      obtain ⟨⟨l,r⟩,hr,hi⟩ := mem_map.mp he
      refine mem_map.mpr ⟨(l,r),hr,?_⟩
      apply Prod.ext
      · apply (layerMap b).injective
        rw [Equiv.apply_symm_apply]
        have h₁ := congrArg Prod.fst eq
        have h₂ := congrArg Prod.fst hi
        exact (congrArg (fun j => Sum.inl (Sum.inr j) : InnerOld H C → Vert H C) h₂).trans h₁
      · apply (layerMap b).injective
        rw [Equiv.apply_symm_apply]
        have h₁ := congrArg Prod.snd eq
        have h₂ := congrArg Prod.snd hi
        exact (congrArg (fun j => Sum.inl (Sum.inr j) : InnerOld H C → Vert H C) h₂).trans h₁
  rw [hE]

theorem relabel_layers {H H' q : Nat} {B C : Type} [Fintype B] [Fintype C]
    [DecidableEq B] [DecidableEq C] (count : H = H') (b : B ≃ C)
    (E : Finset (InnerOld H B × InnerOld H B)) (F : Finset (Fin q × Fin q)) :
    ∃ f : Out H B q ≃ Out H' C q,
      relabelEdges f.toEmbedding (compressedFor E F) =
        compressedFor (relabelEdges (Equiv.sumCongr (finCongr count) b).toEmbedding E) F := by
  classical
  subst H'
  let old := Equiv.sumCongr (layerMap (H := H) b) (Equiv.refl (Fin q))
  let mate := oldHelper (W := Fin q) (bareHelper : Slots H ↪ Vert H B)
  have hm : mate.trans old.toEmbedding = oldHelper (W := Fin q) (bareHelper : Slots H ↪ Vert H C) := rfl
  refine ⟨Equiv.sumCongr old (Equiv.refl (Slots H)),?_⟩
  change relabelEdges (Equiv.sumCongr old (Equiv.refl (Slots H))).toEmbedding
    (Crown.edges mate (sumEdges (compressedBare E) F)) =
    Crown.edges _ (sumEdges (compressedBare (relabelEdges (innerMap b).toEmbedding E)) F)
  rw [relabel_crown,hm,relabel_disjoint,relabel_compressed]
  have hp : relabelEdges (Equiv.refl (Fin q)).toEmbedding F = F := by
    ext ⟨u,v⟩
    rw [mem_relabel_equiv]
    rfl
  rw [hp]

#print axioms relabel_layers

end WidthPaper.ReductionComplete





