import GateLayout

open Finset CNFTrace CNFCompiler CrownCompose

namespace WidthPaper.FinalEmitter

abbrev Core (m : Nat) (β : Type) := Fin m ⊕ InnerOld m β
abbrev Old (m : Nat) (β : Type) (tail : Nat) := Core m β ⊕ Fin tail
abbrev Out (m : Nat) (β : Type) (tail : Nat) :=
  (Vert m β ⊕ Fin tail) ⊕ Slots m

def oldIn {m tail : Nat} {β : Type} : Old m β tail ↪ Out m β tail :=
  ((Function.Embedding.inl : Core m β ↪ Vert m β).sumMap
    (Function.Embedding.refl _)).trans Function.Embedding.inl

def privateIn {m tail : Nat} {β : Type} : Slots m ⊕ Slots m ↪ Out m β tail :=
  ⟨Sum.elim (fun j => .inl (.inl (.inr j))) Sum.inr,by
    rintro (j|j) (k|k) h <;> simp_all⟩

def reblock (m : Nat) (β : Type) (tail : Nat) :
    Old m β tail ⊕ (Slots m ⊕ Slots m) ≃ Out m β tail where
  toFun := Sum.elim oldIn privateIn
  invFun
    | .inl (.inl (.inl v)) => .inl (.inl v)
    | .inl (.inr t) => .inl (.inr t)
    | .inl (.inl (.inr p)) => .inr (.inl p)
    | .inr p => .inr (.inr p)
  left_inv := by rintro ((v|t)|(p|p)) <;> rfl
  right_inv := by rintro (((v|j)|t)|p) <;> rfl

def coreEmb {m : Nat} {β : Type} : InnerOld m β ↪ Core m β := Function.Embedding.inr

def coreLine {m : Nat} {β : Type} [DecidableEq β] {E : Finset (InnerOld m β × InnerOld m β)}
    (p : BagLine E) : BagLine (CNFTrace.relabelEdges coreEmb E) := by
  refine ((isolatedLine m).join p).restrictEdges ?_
  intro e he
  exact Finset.mem_union.mpr (Or.inr he)

noncomputable def compressedFor {m : Nat} {β : Type} [Fintype β] [DecidableEq β]
    {tail : Nat} (E : Finset (InnerOld m β × InnerOld m β)) (F : Finset (Fin tail × Fin tail)) :
    Finset (Out m β tail × Out m β tail) := by
  classical
  exact Crown.edges (oldHelper (bareHelper : Slots m ↪ Vert m β))
    (sumEdges (compressedBare E) F)

private theorem crown_old_iff {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (mate : B ↪ A) (E : Finset (A × A)) (u v : A) :
    (Sum.inl u,Sum.inl v) ∈ Crown.edges mate E ↔ (u,v) ∈ E := by
  simp [Crown.edges]

private theorem bare_on_core {m : Nat} {β : Type} [Fintype β] [DecidableEq β]
    (E : Finset (InnerOld m β × InnerOld m β)) (u v : Core m β) :
    (Sum.inl u,Sum.inl v) ∈ compressedBare E ↔
      (u,v) ∈ CNFTrace.relabelEdges coreEmb E := by
  classical
  simp only [compressedBare,mem_filter,mem_univ,true_and,mem_compressedEdges,compressedRel]
  have noGadget (a b : Vert m β)
      (h : CrownGadget.GadgetEdge (CrownGadget.crownRectangles m β) a b)
      (hu : (Sum.inl (Sum.inl u) : OuterOld m β) = Sum.inl a)
      (hv : (Sum.inl (Sum.inl v) : OuterOld m β) = Sum.inl b) : False := by
    cases h <;> simp_all
  constructor
  · rintro (⟨a,b,ha,h₁,h₂⟩ | ⟨a,b,ha,h₁,h₂⟩)
    · apply mem_map.mpr
      refine ⟨(a,b),ha,?_⟩
      simp only [embed_innerOld,Sum.inl.injEq] at h₁ h₂
      change (Sum.inr a,Sum.inr b) = (u,v)
      exact Prod.ext h₁.symm h₂.symm
    · exact False.elim (noGadget a b ha h₁ h₂)
  · intro h
    obtain ⟨⟨a,b⟩,hm,hab⟩ := mem_map.mp h
    left
    have h₁ : Sum.inr a = u := congrArg Prod.fst hab
    have h₂ : Sum.inr b = v := congrArg Prod.snd hab
    exact ⟨a,b,hm,by simp [h₁],by simp [h₂]⟩

/-- A full edgewise statement for the non-broadcast induced subgraph. -/
theorem compressedFor_induced {m tail : Nat} {β : Type} [Fintype β] [DecidableEq β]
    (E : Finset (InnerOld m β × InnerOld m β)) (F : Finset (Fin tail × Fin tail))
    (u v : Old m β tail) :
    (oldIn u, oldIn v) ∈ compressedFor E F ↔
      (u,v) ∈ sumEdges (CNFTrace.relabelEdges coreEmb E) F := by
  classical
  change (Sum.inl _,Sum.inl _) ∈ Crown.edges _ _ ↔ _
  rw [crown_old_iff]
  cases u <;> cases v <;> simp [sumEdges,bare_on_core]

noncomputable def fullLine {m tail : Nat} {β : Type} [Fintype β] [DecidableEq β]
    {E : Finset (InnerOld m β × InnerOld m β)} {F : Finset (Fin tail × Fin tail)}
    (p : BagLine E) (q : BagLine F) (ht : 0 < q.count) :
    BagLine (compressedFor E F) := by
  classical
  let old := (coreLine p).join q
  let e := reblock m β tail
  let d := old.broadcast (by
    change 0 < (m+p.count)+q.count
    omega) (CNFTrace.relabelEdges e.symm.toEmbedding (compressedFor E F)) (by
      intro u v he
      have hp := (CNFTrace.mem_relabel_equiv e.symm (compressedFor E F) (.inl u) (.inl v)).mp he
      change (oldIn u,oldIn v) ∈ compressedFor E F at hp
      exact (compressedFor_induced E F u v).mp hp)
  have eq : CNFTrace.relabelEdges e.toEmbedding
      (CNFTrace.relabelEdges e.symm.toEmbedding (compressedFor E F)) = compressedFor E F := by
    ext ⟨u,v⟩
    rw [CNFTrace.mem_relabel_equiv,CNFTrace.mem_relabel_equiv]
    simp
  exact eq ▸ d.rename e

/-- The identical construction with the one-target dummy as a one-vertex
empty payload. -/
theorem one_crown_is_compressedFor {m : Nat} {β : Type} [Fintype β] [DecidableEq β]
    (E : Finset (InnerOld m β × InnerOld m β)) (he : Crown.DistinctEdges E) :
    (outerStage E he).formula =
      compressedFor (tail := 1) E ∅ := by
  classical
  have base : compressedEdges E = sumEdges (compressedBare E) (∅ : Finset (Fin 1 × Fin 1)) := by
    ext ⟨u,v⟩
    rcases u with u | u <;> rcases v with v | v
    · simp [compressedBare,sumEdges]
    · simp [compressedRel,sumEdges]
    · simp [compressedRel,sumEdges]
    · simp [compressedRel,sumEdges]
  have help : (outerHelper : Slots m ↪ OuterOld m β) = oldHelper bareHelper := by
    ext q
    rfl
  change Crown.edges outerHelper (compressedEdges E) = _
  rw [base,help]
  rfl

theorem zero_crown_is_compressedFor {m : Nat} {β : Type} [Fintype β] [DecidableEq β]
    (E : Finset (InnerOld m β × InnerOld m β)) (K : Nat) :
    protectedOuterEdges E K = compressedFor E (pathEdges (3*K+1)) := by
  unfold protectedOuterEdges compressedFor
  congr 1
  exact Subsingleton.elim _ _

end WidthPaper.FinalEmitter
