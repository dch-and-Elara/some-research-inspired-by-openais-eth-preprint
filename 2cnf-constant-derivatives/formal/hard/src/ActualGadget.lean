import Compose
import Cover

/-! Specialization to the actual rectangle replacement of the dense first
crown. The only projection supplied by the caller is the old compiler parity. -/

open Finset
open scoped BigOperators

namespace CrownCompose

open Crown

section Assignments

variable {K J Y : Type*} [Fintype K] [Fintype J] [DecidableEq K] [DecidableEq J] [DecidableEq Y]

private def usedBits (e : K × J ↪ Y) (b : K → J → Bool) : Finset Y :=
  ((univ : Finset (K × J)).filter fun p => b p.1 p.2).map e

omit [DecidableEq K] [DecidableEq J] [DecidableEq Y] in
private theorem mem_usedBits (e : K × J ↪ Y) (b : K → J → Bool) (p : K × J) :
    e p ∈ usedBits e b ↔ b p.1 p.2 = true := by
  simp [usedBits]

/-- Each subset of the helper set is exactly one Boolean state of its
indexed helper slots. -/
private theorem sum_helper_states (e : K × J ↪ Y) (f : Finset Y → Bit) :
    (∑ T ∈ (univ.map e).powerset, f T) = ∑ b : K → J → Bool, f (usedBits e b) := by
  classical
  symm
  refine sum_bij (fun b _ => usedBits e b) ?_ ?_ ?_ ?_
  · intro b _
    exact mem_powerset.mpr (map_subset_map.mpr (filter_subset _ _))
  · intro a _ b _ hab
    change usedBits e a = usedBits e b at hab
    funext i j
    have h : a i j = true ↔ b i j = true := by
      rw [← mem_usedBits e a (i, j), hab, mem_usedBits e b (i, j)]
    cases ha : a i j <;> cases hb : b i j <;> simp_all
  · intro S hS
    refine ⟨fun i j => decide (e (i, j) ∈ S), mem_univ _, ?_⟩
    ext y
    constructor
    · intro hy
      obtain ⟨⟨i, j⟩, hb, rfl⟩ := mem_map.mp hy
      have ht := (mem_filter.mp hb).2
      exact of_decide_eq_true ht
    · intro hy
      obtain ⟨⟨i, j⟩, _, rfl⟩ := mem_map.mp (mem_powerset.mp hS hy)
      exact (mem_usedBits _ _ _).mpr (decide_eq_true hy)
  · intro _ _
    rfl

end Assignments

abbrev InnerOld (m : ℕ) (β : Type*) := Fin m ⊕ β
abbrev Boundary (m : ℕ) (β : Type*) := InnerOld m β ⊕ Fin m
abbrev Rect (m : ℕ) := CrownGadget.CrownRectangle m
abbrev Slots (m : ℕ) := Rect m × Fin 3
abbrev Vert (m : ℕ) (β : Type*) := CrownGadget.Vertex (CrownGadget.CrownVertex m β) (Rect m)
abbrev OuterOld (m : ℕ) (β : Type*) := Vert m β ⊕ Fin 1

noncomputable instance outerOldDecEq (m : ℕ) (β : Type*) : DecidableEq (OuterOld m β) :=
  Classical.decEq _

variable {m : ℕ} {β : Type*} [Fintype β] [DecidableEq β]

def innerHelper : Fin m ↪ InnerOld m β := Function.Embedding.inl

def outerHelper : Slots m ↪ OuterOld m β :=
  Function.Embedding.inr.trans Function.Embedding.inl

/-- The dense crown places old coordinates before the markers. The rectangle
cover places markers first. The two extra inl tags reserve helpers and dummy. -/
def boundaryEmbedding : Boundary m β ↪ OuterOld m β :=
  (Equiv.sumComm (InnerOld m β) (Fin m)).toEmbedding.trans
    (Function.Embedding.inl.trans Function.Embedding.inl)

omit [Fintype β] [DecidableEq β] in
@[simp] theorem embed_innerOld (x : InnerOld m β) :
    (boundaryEmbedding (Sum.inl x : Boundary m β)) = Sum.inl (Sum.inl (Sum.inr x)) := rfl

omit [Fintype β] [DecidableEq β] in
@[simp] theorem embed_innerMarker (i : Fin m) :
    (boundaryEmbedding (Sum.inr i : Boundary m β)) = Sum.inl (Sum.inl (Sum.inl i)) := rfl

omit [Fintype β] [DecidableEq β] in
@[simp] theorem embed_outerHelper (p : Slots m) :
    (outerHelper p : OuterOld m β) = Sum.inl (Sum.inr p) := rfl

private def outerDummy : OuterOld m β := Sum.inr 0

omit [DecidableEq β] in
private theorem boundary_disjoint_helpers :
    Disjoint ((univ : Finset (Boundary m β)).map boundaryEmbedding)
      (helpers (outerHelper : Slots m ↪ OuterOld m β)) := by
  apply disjoint_left.mpr
  intro x hx hy
  obtain ⟨b, _, rfl⟩ := mem_map.mp hx
  obtain ⟨p, _, hp⟩ := mem_map.mp hy
  cases b <;> simp at hp

/-- Keep the original clauses and add exactly the actual gadget clauses.
The extra Unit coordinate occurs in neither family. -/
def compressedRel (E : Finset (InnerOld m β × InnerOld m β)) (x y : OuterOld m β) : Prop :=
  (∃ a b, (a, b) ∈ E ∧ x = boundaryEmbedding (Sum.inl a) ∧ y = boundaryEmbedding (Sum.inl b)) ∨
  ∃ a b : Vert m β, CrownGadget.GadgetEdge (CrownGadget.crownRectangles m β) a b ∧
    x = Sum.inl a ∧ y = Sum.inl b

noncomputable def compressedEdges (E : Finset (InnerOld m β × InnerOld m β)) :
    Finset (OuterOld m β × OuterOld m β) := by
  classical
  exact univ.filter (fun p => compressedRel E p.1 p.2)

omit [DecidableEq β] in
@[simp] theorem mem_compressedEdges (E : Finset (InnerOld m β × InnerOld m β))
    (x y : OuterOld m β) : (x, y) ∈ compressedEdges E ↔ compressedRel E x y := by
  classical simp [compressedEdges]

omit [DecidableEq β] in
theorem compressedEdges_distinct {E : Finset (InnerOld m β × InnerOld m β)}
    (hE : DistinctEdges E) : DistinctEdges (compressedEdges E) := by
  rintro ⟨x,y⟩ hxy
  rcases (mem_compressedEdges E x y).mp hxy with ⟨a,b,ha,rfl,rfl⟩ | ⟨a,b,ha,rfl,rfl⟩
  · exact fun h => hE (a,b) ha (Sum.inl.inj (boundaryEmbedding.injective h))
  · exact fun h => CrownGadget.gadget_edge_distinct _ ha (Sum.inl.inj h)

private def boundaryState (U : Finset (Boundary m β)) (a : CrownGadget.CrownVertex m β) : Bool :=
  decide ((Equiv.sumComm (Fin m) (InnerOld m β)) a ∈ U)

omit [Fintype β] in
@[simp] private theorem boundaryState_marker (U : Finset (Boundary m β)) (i : Fin m) :
    boundaryState U (Sum.inl i) = true ↔ Sum.inr i ∈ U := by simp [boundaryState]

omit [Fintype β] in
@[simp] private theorem boundaryState_old (U : Finset (Boundary m β)) (x : InnerOld m β) :
    boundaryState U (Sum.inr x) = true ↔ x ∈ U.toLeft := by simp [boundaryState]

omit [Fintype β] [DecidableEq β] in
private theorem crownEdge_iff (i : Fin m) (x : InnerOld m β) :
    CrownGadget.CrownEdge (Sum.inl i : CrownGadget.CrownVertex m β) (Sum.inr x) ↔
      x ≠ innerHelper i := by
  cases x <;> simp [CrownGadget.CrownEdge, innerHelper, ne_comm]

/-- Dense marker clauses come from the imported crown. Cover lists the
same edges in reverse order; positive disjunction is symmetric. -/
private theorem dense_satisfies (E : Finset (InnerOld m β × InnerOld m β))
    (U : Finset (Boundary m β)) :
    Satisfies (edges innerHelper E) U ↔
      Satisfies E U.toLeft ∧ CrownGadget.Satisfies CrownGadget.CrownEdge (boundaryState U) := by
  constructor
  · intro H
    refine ⟨?_, ?_⟩
    · intro a ha
      have hmem : ((Sum.inl a.1 : Boundary m β), Sum.inl a.2) ∈ edges innerHelper E :=
        mem_union.mpr (Or.inl (mem_image.mpr ⟨a,ha,rfl⟩))
      simpa using H _ hmem
    · intro x y hxy
      cases x with
      | inl i =>
        cases y with
        | inl j => exact False.elim hxy
        | inr a =>
          have ha := (crownEdge_iff i a).mp hxy
          have hmem : ((Sum.inl a : Boundary m β), Sum.inr i) ∈ edges innerHelper E := by
            apply mem_union_right
            exact mem_image.mpr ⟨(i,a), mem_filter.mpr
              ⟨mem_product.mpr ⟨mem_univ _, mem_univ _⟩, ha⟩, rfl⟩
          have hh := H _ hmem
          simpa [CrownGadget.holdsOr, or_comm] using hh
      | inr a => cases y <;> exact False.elim hxy
  · rintro ⟨hE,hC⟩ p hp
    rcases mem_union.mp hp with hp | hp
    · obtain ⟨a, ha, rfl⟩ := mem_image.mp hp
      simpa using hE a ha
    · obtain ⟨a, ha, rfl⟩ := mem_image.mp hp
      have hh := hC ((crownEdge_iff a.1 a.2).mpr (mem_filter.mp ha).2)
      simpa [CrownGadget.holdsOr, or_comm] using hh

omit [Fintype β] [DecidableEq β] in
private theorem comp_boundary_mem (U : Finset (OuterOld m β)) (b : Rect m → CrownGadget.HelperState)
    (x : Boundary m β) :
    boundaryEmbedding x ∈ U ∪ usedBits outerHelper b ↔ x ∈ pull boundaryEmbedding U := by
  have hn : boundaryEmbedding x ∉ usedBits outerHelper b := by
    intro hh
    obtain ⟨p, _, hp⟩ := mem_map.mp hh
    cases x <;> simp at hp
  simp [hn]

omit [Fintype β] in
private theorem comp_assignment (U : Finset (OuterOld m β))
    (hU : Disjoint (helpers (outerHelper : Slots m ↪ OuterOld m β)) U)
    (b : Rect m → CrownGadget.HelperState) (x : Vert m β) :
    (Sum.inl x : OuterOld m β) ∈ U ∪ usedBits outerHelper b ↔
      CrownGadget.extend (boundaryState (pull boundaryEmbedding U)) b x = true := by
  cases x with
  | inl a =>
    cases a with
    | inl i => simpa [CrownGadget.extend] using comp_boundary_mem U b (Sum.inr i)
    | inr y => simpa [CrownGadget.extend] using comp_boundary_mem U b (Sum.inl y)
  | inr p =>
    have hn : (outerHelper p : OuterOld m β) ∉ U :=
      (disjoint_left.mp hU) (mem_helpers outerHelper p)
    change outerHelper p ∈ U ∪ usedBits outerHelper b ↔ b p.1 p.2 = true
    rw [mem_union, or_iff_right hn, mem_usedBits]

private theorem compressed_satisfies (E : Finset (InnerOld m β × InnerOld m β))
    (U : Finset (OuterOld m β))
    (hU : Disjoint (helpers (outerHelper : Slots m ↪ OuterOld m β)) U)
    (b : Rect m → CrownGadget.HelperState) :
    Satisfies (compressedEdges E) (U ∪ usedBits outerHelper b) ↔
      Satisfies E (pull boundaryEmbedding U).toLeft ∧
      CrownGadget.Satisfies (CrownGadget.GadgetEdge (CrownGadget.crownRectangles m β))
        (CrownGadget.extend (boundaryState (pull boundaryEmbedding U)) b) := by
  constructor
  · intro H
    constructor
    · rintro ⟨x,y⟩ hxy
      have hh := H (boundaryEmbedding (Sum.inl x), boundaryEmbedding (Sum.inl y))
        ((mem_compressedEdges E _ _).mpr (Or.inl ⟨x,y,hxy,rfl,rfl⟩))
      simpa only [comp_boundary_mem, mem_toLeft] using hh
    · intro x y hxy
      have hh := H (Sum.inl x, Sum.inl y) ((mem_compressedEdges E _ _).mpr
        (Or.inr ⟨x,y,hxy,rfl,rfl⟩))
      simpa only [CrownGadget.holdsOr, comp_assignment U hU b] using hh
  · rintro ⟨hE,hG⟩ ⟨x,y⟩ hxy
    rcases (mem_compressedEdges E _ _).mp hxy with ⟨a,b',ha,rfl,rfl⟩ | ⟨a,b',ha,rfl,rfl⟩
    · simpa only [comp_boundary_mem, mem_toLeft] using hE (a,b') ha
    · simpa only [CrownGadget.holdsOr, comp_assignment U hU b] using hG ha

/-- Exact DR G = H₁ on every outside assignment, including either value
of the unused outer dummy. Uses the actual gadget and its exact edge cover. -/
theorem actual_gadget_projection (E : Finset (InnerOld m β × InnerOld m β))
    (U : Finset (OuterOld m β))
    (hU : Disjoint (helpers (outerHelper : Slots m ↪ OuterOld m β)) U) :
    paritySum (truth (compressedEdges E)) (helpers outerHelper) U =
      truth (edges innerHelper E) (pull boundaryEmbedding U) := by
  classical
  unfold paritySum helpers
  rw [sum_helper_states]
  let V := pull boundaryEmbedding U
  let P := Satisfies E V.toLeft
  calc
    _ = ∑ b : Rect m → CrownGadget.HelperState,
        CrownGadget.indicator (P ∧ CrownGadget.Satisfies
          (CrownGadget.GadgetEdge (CrownGadget.crownRectangles m β))
          (CrownGadget.extend (boundaryState V) b)) := by
      apply sum_congr rfl
      intro b _
      exact congrArg CrownGadget.indicator (propext (compressed_satisfies E U hU b))
    _ = CrownGadget.indicator (P ∧ CrownGadget.Satisfies CrownGadget.CrownEdge (boundaryState V)) :=
      CrownGadget.compressed_crown_parity (boundaryState V) P
    _ = _ := (congrArg CrownGadget.indicator (propext (dense_satisfies E V))).symm

omit [DecidableEq β] in
private theorem dummy_absent_edge (E : Finset (InnerOld m β × InnerOld m β))
    {x y : OuterOld m β} (he : (x,y) ∈ compressedEdges E) :
    x ≠ outerDummy ∧ y ≠ outerDummy := by
  rcases (mem_compressedEdges E x y).mp he with ⟨a,b,_,rfl,rfl⟩ | ⟨a,b,_,rfl,rfl⟩ <;>
    simp [outerDummy]

omit [DecidableEq β] in
private theorem dummy_truth_invariant (E : Finset (InnerOld m β × InnerOld m β))
    (U : Finset (OuterOld m β)) :
    truth (compressedEdges E) (insert outerDummy U) = truth (compressedEdges E) U := by
  classical
  have hiff : Satisfies (compressedEdges E) (insert outerDummy U) ↔ Satisfies (compressedEdges E) U := by
    constructor
    · intro h p hp
      obtain ⟨hx,hy⟩ := dummy_absent_edge E hp
      simpa [hx,hy] using h p hp
    · intro h p hp
      exact (h p hp).imp (fun ha => mem_insert.mpr (Or.inr ha)) (fun ha => mem_insert.mpr (Or.inr ha))
  simp [truth, bit, hiff]

omit [DecidableEq β] in
private theorem fresh_compressed (E : Finset (InnerOld m β × InnerOld m β)) :
    Fresh outerHelper (anfOf (truth (compressedEdges E))) outerDummy := by
  constructor
  · intro hh
    obtain ⟨i, _, h⟩ := mem_map.mp hh
    simp [outerDummy] at h
  · intro A hA
    have h0 : NoCover (anfOf (truth (compressedEdges E))) {outerDummy} := by
      apply (constant_zero_iff_noCover _ _).mp
      intro U _
      rw [eval_anfOf]
      have htwo : ({outerDummy} : Finset (OuterOld m β)).powerset = {∅, {outerDummy}} := by
        ext T
        simp [subset_singleton_iff]
      have hne : (∅ : Finset (OuterOld m β)) ≠ {outerDummy} := by
        intro h
        have hm := (Finset.ext_iff.mp h outerDummy).mpr (mem_singleton_self _)
        exact notMem_empty _ hm
      rw [paritySum, htwo, sum_insert (by simpa only [mem_singleton] using hne),
        sum_singleton, union_empty, union_singleton, dummy_truth_invariant, ← two_mul]
      exact zero_mul _
    exact h0 A (singleton_subset_iff.mpr hA)

/-- The actual second crown, formed by crowning the compressed clause list. -/
noncomputable def outerStage (E : Finset (InnerOld m β × InnerOld m β)) (hE : DistinctEdges E) :
    Stage (OuterOld m β) (Slots m) where
  helper := outerHelper
  base := compressedEdges E
  baseANF := anfOf (truth (compressedEdges E))
  dummy := outerDummy
  enough := by rw [CrownGadget.crown_helper_count]; omega
  odd := by
    rw [CrownGadget.crown_helper_count]
    exact ⟨3 * Nat.clog 2 m + 1, by omega⟩
  fresh := fresh_compressed E
  distinct := compressedEdges_distinct hE
  realizes := fun U => congrFun (eval_anfOf _) U

theorem outer_projects (first : Stage (InnerOld m β) (Fin m))
    (hfirst : first.helper = innerHelper) :
    (outerStage first.base first.distinct).Projects boundaryEmbedding first.output := by
  refine ⟨boundary_disjoint_helpers, ?_⟩
  intro U hU
  change paritySum (truth (compressedEdges first.base)) (helpers outerHelper) U =
    truth (edges first.helper first.base) (pull boundaryEmbedding U)
  rw [hfirst]
  exact actual_gadget_projection first.base U hU

theorem outer_guard_size (first : Stage (InnerOld m β) (Fin m)) :
    (outerStage first.base first.distinct).guardSize =
      (outerStage first.base first.distinct).cost + Fintype.card (Boundary m β) := by
  simp [Stage.guardSize, Stage.cost, CrownGadget.CrownVertex]
  omega

/-- Concrete final 2CNF BCD endpoint, with no assumed second projection.
Under the strict first guard cutoff, the actual sizes imply the outer cutoff. -/
theorem actual_two_crowns_bcd_iff {X : Type*} [Fintype X] [DecidableEq X]
    (first : Stage (InnerOld m β) (Fin m)) (hfirst : first.helper = innerHelper)
    (e : X ↪ InnerOld m β) (f : Finset X → Bit) (hproj : first.Projects e f)
    (hn : Nonconstant f) (k : ℕ) (hk : first.cost + k < first.guardSize) :
    BoundedDerivative (outerStage first.base first.distinct).output 1
      ((outerStage first.base first.distinct).cost + (first.cost + k)) ↔
      BoundedDerivative f 1 k := by
  apply two_crowns_bcd_iff first (outerStage first.base first.distinct) e boundaryEmbedding f
    hproj (outer_projects first hfirst) hn k hk
  rw [outer_guard_size first]
  change first.cost + k < Fintype.card (Boundary m β) - 1 at hk
  omega

end CrownCompose

