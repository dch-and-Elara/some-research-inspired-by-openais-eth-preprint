import NoDummy
import FiniteCompiler

namespace CNFCompiler

open Finset Crown CrownCompose
open scoped BigOperators

variable {V W K : Type*} [DecidableEq V] [DecidableEq W]

/-- ANF of the product on disjoint coordinate sets. -/
def tensor (q : ANF V) (r : ANF W) : ANF (V ⊕ W) :=
  fun T => q T.toLeft * r T.toRight

omit [DecidableEq V] [DecidableEq W] in
theorem noCover_tensor (q : ANF V) (r : ANF W) (S : Finset (V ⊕ W)) :
    NoCover (tensor q r) S ↔ NoCover q S.toLeft ∨ NoCover r S.toRight := by
  classical
  constructor
  · intro hz
    by_contra h
    push_neg at h
    unfold NoCover at h
    push_neg at h
    obtain ⟨⟨A,hA,ha⟩,⟨B,hB,hb⟩⟩ := h
    have hc : S ⊆ A.disjSum B := subset_disjSum.mpr ⟨hA,hB⟩
    have hm : ∀ x y : Bit, x ≠ 0 → y ≠ 0 → x * y ≠ 0 := by decide
    exact (hm _ _ ha hb) (by simpa [tensor] using hz _ hc)
  · rintro (h | h) T hT
    · simp [tensor,h _ (toLeft_subset_toLeft hT)]
    · simp [tensor,h _ (toRight_subset_toRight hT)]

omit [DecidableEq V] [DecidableEq W] in
/-- A path payload with no uncovered set up to budget can be eliminated from a zero decision. -/
theorem bounded_noCover_tensor (q : ANF V) (r : ANF W) (k : ℕ)
    (hr : ∀ B, NoCover r B → k < B.card) :
    (∃ S, NoCover (tensor q r) S ∧ S.card ≤ k) ↔
      ∃ A, NoCover q A ∧ A.card ≤ k := by
  constructor
  · rintro ⟨S,hs,hk⟩
    have hc := card_toLeft_add_card_toRight (u := S)
    rcases (noCover_tensor q r S).mp hs with h | h
    · exact ⟨S.toLeft,h,by omega⟩
    · have := hr S.toRight h
      omega
  · rintro ⟨A,ha,hk⟩
    refine ⟨A.disjSum ∅, (noCover_tensor q r _).mpr (Or.inl ?_), by simpa using hk⟩
    rwa [toLeft_disjSum]

def sumEdges (E : Finset (V × V)) (G : Finset (W × W)) :
    Finset ((V ⊕ W) × (V ⊕ W)) :=
  E.map (Function.Embedding.inl.prodMap Function.Embedding.inl) ∪
    G.map (Function.Embedding.inr.prodMap Function.Embedding.inr)

theorem sumEdges_distinct (E : Finset (V × V)) (G : Finset (W × W))
    (hE : DistinctEdges E) (hG : DistinctEdges G) : DistinctEdges (sumEdges E G) := by
  intro p hp he
  rcases mem_union.mp hp with hl | hr
  · obtain ⟨⟨u,v⟩,hu,rfl⟩ := mem_map.mp hl
    exact hE (u,v) hu (Sum.inl.inj he)
  · obtain ⟨⟨u,v⟩,hu,rfl⟩ := mem_map.mp hr
    exact hG (u,v) hu (Sum.inr.inj he)

theorem sumEdges_satisfies (E : Finset (V × V)) (G : Finset (W × W)) (T : Finset (V ⊕ W)) :
    Satisfies (sumEdges E G) T ↔ Satisfies E T.toLeft ∧ Satisfies G T.toRight := by
  constructor
  · intro h
    refine ⟨?_,?_⟩
    · intro p hp
      have h' := h (Sum.inl p.1, Sum.inl p.2) (mem_union_left _ (mem_map_of_mem _ hp))
      simpa using h'
    · intro p hp
      have h' := h (Sum.inr p.1, Sum.inr p.2) (mem_union_right _ (mem_map_of_mem _ hp))
      simpa using h'
  · rintro ⟨hl,hr⟩ p hp
    rcases mem_union.mp hp with h | h
    · obtain ⟨⟨u,v⟩,hm,rfl⟩ := mem_map.mp h
      simpa using hl (u,v) hm
    · obtain ⟨⟨u,v⟩,hm,rfl⟩ := mem_map.mp h
      simpa using hr (u,v) hm

theorem sumEdges_truth (E : Finset (V × V)) (G : Finset (W × W)) (T : Finset (V ⊕ W)) :
    truth (sumEdges E G) T = tensor (truth E) (truth G) T := by
  classical
  unfold truth bit tensor
  rw [sumEdges_satisfies]
  by_cases h : Satisfies E T.toLeft <;> by_cases h' : Satisfies G T.toRight <;> simp [h,h']

omit [DecidableEq V] [DecidableEq W] in
theorem tensor_parity (q : ANF V) (r : ANF W) (S : Finset (V ⊕ W)) :
    ClauseAddress.paritySum (tensor q r) S =
       tensor (ClauseAddress.paritySum q) (ClauseAddress.paritySum r) S := by
  unfold ClauseAddress.paritySum tensor
  rw [Finset.sum_mul_sum, ← Finset.sum_product']
  symm
  refine sum_bij (fun p _ => p.1.disjSum p.2) ?_ ?_ ?_ ?_
  · intro p hp
    have hl := (mem_product.mp hp).1
    have hr := (mem_product.mp hp).2
    refine mem_powerset.mpr ?_
    change p.1.disjSum p.2 ⊆ S
    rw [← toLeft_disjSum_toRight (u := S)]
    exact disjSum_mono (mem_powerset.mp hl) (mem_powerset.mp hr)
  · intro p _ t _ he
    exact Prod.ext (by simpa using congrArg toLeft he) (by simpa using congrArg toRight he)
  · intro T hT
    have hs := mem_powerset.mp hT
    exact ⟨(T.toLeft,T.toRight), mem_product.mpr
      ⟨mem_powerset.mpr (toLeft_subset_toLeft hs),mem_powerset.mpr (toRight_subset_toRight hs)⟩,
      toLeft_disjSum_toRight (u := T)⟩
  · intro p _
    simp

theorem sumEdges_anf (E : Finset (V × V)) (G : Finset (W × W)) :
    anfOf (truth (sumEdges E G)) = tensor (anfOf (truth E)) (anfOf (truth G)) := by
  rw [funext (sumEdges_truth E G)]
  exact funext (tensor_parity _ _)

variable [Fintype V] [Fintype W]

theorem sumEdges_vanishing (h : K ↪ V) (E : Finset (V × V)) (G : Finset (W × W))
    (hf : anfOf (truth G) univ = 0) :
    Vanishing (h.trans (Function.Embedding.inl : V ↪ V ⊕ W)) (anfOf (truth (sumEdges E G))) := by
  rw [sumEdges_anf]
  constructor
  · simp [tensor,hf]
  · intro i
    have hright : ((univ : Finset (V ⊕ W)).erase (Sum.inl (h i))).toRight = univ := by
      ext w
      simp
    change tensor _ _ ((univ : Finset (V ⊕ W)).erase (Sum.inl (h i))) = 0
    simp [tensor,hright,hf]

end CNFCompiler
