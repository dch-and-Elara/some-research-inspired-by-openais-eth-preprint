import TraceIdentity
import GraphRelabel

namespace CNFTrace

open Finset Crown CrownCompose CNFCompiler

def padCount (m : Nat) : Nat := if m % 2 = 0 then 3 else if m = 1 then 2 else 0

theorem padCount_odd (m : Nat) : Odd (m + padCount m) := by
  rw [Nat.odd_iff]
  unfold padCount
  split
  · omega
  · split <;> omega

theorem padCount_enough (m : Nat) : 3 ≤ m + padCount m := by
  unfold padCount
  split
  · omega
  · split <;> omega

private theorem pad_path_zero : anfOf (truth (pathEdges 0)) univ = 1 := by
  simpa [allowed,b,TwoCNFWidth.PathPayload.pathParity] using
    actual_path_anf ([] : List Bool)

private theorem pad_path_three : anfOf (truth (pathEdges 3)) univ = 1 := by
  simpa [allowed,b,TwoCNFWidth.PathPayload.pathParity] using
    actual_path_anf ([false,false,false] : List Bool)

theorem pad_path_odd (m : Nat) : paritySum (truth (pathEdges (padCount m))) univ ∅ = 1 := by
  have h (p : Nat) : paritySum (truth (pathEdges p)) univ ∅ = anfOf (truth (pathEdges p)) univ := by
    simp [paritySum,anfOf,ClauseAddress.paritySum]
  rw [h]
  have hg : ∀ p : Nat, p = 3 ∨ p = 2 ∨ p = 0 → anfOf (truth (pathEdges p)) univ = 1 := by
    rintro p (rfl | rfl | rfl)
    · exact pad_path_three
    · exact two_point_full
    · exact pad_path_zero
  apply hg
  unfold padCount
  split
  · exact Or.inl rfl
  · split
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)

variable {V W : Type} [DecidableEq V] [DecidableEq W]

theorem parity_sumEdges (E : Finset (V × V)) (G : Finset (W × W))
    (A : Finset V) (B : Finset W) (U : Finset (V ⊕ W)) :
    paritySum (truth (sumEdges E G)) (A.disjSum B) U =
      paritySum (truth E) A U.toLeft * paritySum (truth G) B U.toRight := by
  have h : (fun T => truth (sumEdges E G) (U ∪ T)) =
      tensor (fun S => truth E (U.toLeft ∪ S)) (fun S => truth G (U.toRight ∪ S)) := by
    funext T
    rw [sumEdges_truth]
    simp [tensor,Finset.toLeft_union,Finset.toRight_union]
  change ClauseAddress.paritySum (fun T => truth (sumEdges E G) (U ∪ T)) (A.disjSum B) = _
  rw [h,tensor_parity]
  simp only [tensor,toLeft_disjSum,toRight_disjSum,ClauseAddress.paritySum,paritySum]

section Net

variable {I : Type} [Fintype I] [DecidableEq I]

abbrev GateVertex (c : Checked I) := Vertex (I ⊕ Fin c.table.length) (GateClauseIndex c.gates)
abbrev GateHidden (c : Checked I) := NetHiddenType c.gates
abbrev Padding (c : Checked I) := Fin (padCount (Fintype.card (GateHidden c)))
abbrev Helpers (c : Checked I) := GateHidden c ⊕ Padding c
abbrev FirstCount (c : Checked I) := Fintype.card (Helpers c)
abbrev PaddedVertex (c : Checked I) := GateVertex c ⊕ Padding c
abbrev NormalVertex (c : Checked I) := Fin (FirstCount c) ⊕ I

noncomputable def rawGraph (c : Checked I) : Finset (PaddedVertex c × PaddedVertex c) :=
  sumEdges (positiveEdges (gateCNF c.gates c.out)) (pathEdges (padCount _))

def rawPublic (c : Checked I) : I ↪ PaddedVertex c :=
  (netPublic c.gates).trans Function.Embedding.inl

def rawPrivate (c : Checked I) : Helpers c ↪ PaddedVertex c :=
  (netHidden c.gates).sumMap (Function.Embedding.refl _)

def layout (c : Checked I) (order : Helpers c ≃ Fin (FirstCount c)) :
    PaddedVertex c ≃ NormalVertex c :=
  (((Equiv.sumCongr (netSites c.gates).symm (Equiv.refl (Padding c))).trans
      (Equiv.sumAssoc I (GateHidden c) (Padding c))).trans
      (Equiv.sumComm I (Helpers c))).trans (Equiv.sumCongr order (Equiv.refl I))

@[simp] theorem layout_public (c : Checked I) (order : Helpers c ≃ Fin (FirstCount c)) (i : I) :
    layout c order (rawPublic c i) = .inr i := by
  simp [layout, rawPublic, netPublic]

@[simp] theorem layout_private (c : Checked I) (order : Helpers c ≃ Fin (FirstCount c))
    (r : Helpers c) : layout c order (rawPrivate c r) = .inl (order r) := by
  rcases r with i | i <;> simp [layout,rawPrivate,netHidden]

noncomputable def normalGraph (c : Checked I) (order : Helpers c ≃ Fin (FirstCount c)) :
    Finset (NormalVertex c × NormalVertex c) :=
  relabelEdges (layout c order).toEmbedding (rawGraph c)

theorem normal_distinct (c : Checked I) (order : Helpers c ≃ Fin (FirstCount c)) :
    DistinctEdges (normalGraph c order) :=
  relabel_distinct _ _ (sumEdges_distinct _ _ (positiveEdges_distinct _) (path_distinct _))

theorem first_odd (c : Checked I) : Odd (FirstCount c) := by
  simpa only [Fintype.card_sum,Fintype.card_fin] using padCount_odd (Fintype.card (GateHidden c))

theorem first_enough (c : Checked I) : 3 ≤ FirstCount c := by
  simpa only [Fintype.card_sum,Fintype.card_fin] using padCount_enough (Fintype.card (GateHidden c))

private theorem padding_helpers (c : Checked I) :
    helpers (rawPrivate c) =
      (helpers (netHidden c.gates)).disjSum (univ : Finset (Padding c)) := by
  ext v
  cases v with
  | inl w =>
    constructor
    · intro hw
      obtain ⟨r,_,hr⟩ := mem_map.mp hw
      cases r with
      | inl r => exact mem_disjSum.mpr (Or.inl ⟨_,mem_helpers _ r,hr⟩)
      | inr r => cases hr
    · intro hw
      have hh : w ∈ helpers (netHidden c.gates) := by simpa using hw
      obtain ⟨r,hr,rfl⟩ := mem_map.mp hh
      exact mem_helpers (rawPrivate c) (Sum.inl r)
  | inr w =>
    exact ⟨fun _ => by simp,fun _ => mem_helpers (rawPrivate c) (Sum.inr w)⟩

theorem raw_projection (c : Checked I) (U : Finset (PaddedVertex c))
    (hU : Disjoint (helpers (rawPrivate c)) U) :
    paritySum (truth (rawGraph c)) (helpers (rawPrivate c)) U =
      b (Sum.elim (readBits (pull (rawPublic c) U))
        (trace c.gates (readBits (pull (rawPublic c) U))) c.out) := by
  have hU1 : Disjoint (helpers (netHidden c.gates)) U.toLeft := by
    apply disjoint_left.mpr
    intro v hv hu
    exact disjoint_left.mp hU (by rw [padding_helpers]; simpa using hv) (mem_toLeft.mp hu)
  have hU2 : U.toRight = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro v hv
    exact disjoint_left.mp hU (mem_helpers (rawPrivate c) (Sum.inr v)) (mem_toRight.mp hv)
  have he : pull (netPublic c.gates) U.toLeft = pull (rawPublic c) U := by
    ext v
    simp [rawPublic]
  rw [rawGraph,padding_helpers,parity_sumEdges,hU2,pad_path_odd,mul_one]
  exact (compiled_netlist_derivative c.gates c.out U.toLeft hU1).trans (by rw [he])

theorem normal_projection (c : Checked I) (order : Helpers c ≃ Fin (FirstCount c))
    (U : Finset (NormalVertex c))
    (hU : Disjoint (helpers (innerHelper : Fin (FirstCount c) ↪ NormalVertex c)) U) :
    paritySum (truth (normalGraph c order)) (helpers (innerHelper : Fin (FirstCount c) ↪ NormalVertex c)) U =
      b (Sum.elim (readBits U.toRight) (trace c.gates (readBits U.toRight)) c.out) := by
  let e := (layout c order).toEmbedding
  have hmap : (helpers (rawPrivate c)).map e =
      helpers (innerHelper : Fin (FirstCount c) ↪ NormalVertex c) := by
    ext v
    constructor
    · intro hv
      obtain ⟨w,hw,rfl⟩ := mem_map.mp hv
      obtain ⟨r,_,rfl⟩ := mem_map.mp hw
      change layout c order (rawPrivate c r) ∈ _
      rw [layout_private]
      exact mem_helpers _ _
    · intro hv
      obtain ⟨j,_,rfl⟩ := mem_map.mp hv
      refine mem_map.mpr ⟨rawPrivate c (order.symm j),mem_helpers _ _,?_⟩
      change layout c order (rawPrivate c (order.symm j)) = Sum.inl j
      simp
  have hd : Disjoint (helpers (rawPrivate c)) (pull e U) := by
    apply disjoint_left.mpr
    intro v hv hu
    exact disjoint_left.mp hU (hmap ▸ mem_map_of_mem e hv) ((mem_pull _ _ _).mp hu)
  have he : pull (rawPublic c) (pull e U) = U.toRight := by
    ext i
    simp only [mem_pull,mem_toRight]
    change layout c order (rawPublic c i) ∈ U ↔ _
    rw [layout_public]
  rw [← hmap,normalGraph,relabel_parity,raw_projection c _ hd,he]

end Net
end CNFTrace
