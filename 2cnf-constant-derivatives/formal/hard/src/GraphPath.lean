import FiniteCompiler
import PathPayload
import Mathlib.Data.Fin.Tuple.Basic

namespace CNFCompiler

open Finset Crown CrownCompose
open scoped BigOperators
open TwoCNFWidth.PathPayload

/-- Ordinary positive clauses of the path, on zero-based consecutive vertices. -/
def pathEdges (n : ℕ) : Finset (Fin n × Fin n) :=
  univ.filter fun p => p.1.val + 1 = p.2.val

theorem path_distinct (n : ℕ) : DistinctEdges (pathEdges n) := by
  intro p hp he
  have h := (mem_filter.mp hp).2
  rw [he] at h
  omega

def walk : (pins : List Bool) → Bool → (Fin pins.length → Bool) → Bool
  | [], _, _ => true
  | p :: ps, prev, a =>
      ((!p || !a (0 : Fin (ps.length+1))) && (prev || a (0 : Fin (ps.length+1)))) && walk ps (a (0 : Fin (ps.length+1))) (a ∘ Fin.succ)

private def headTail (n : ℕ) : (Bool × (Fin n → Bool)) ≃ (Fin (n+1) → Bool) where
  toFun t := Fin.cons t.1 t.2
  invFun a := (a 0, a ∘ Fin.succ)
  left_inv t := by
    ext i <;> simp
  right_inv a := by
    funext i
    cases i using Fin.cases <;> simp [Function.comp_def]

private theorem b_xor (x y : Bool) : b (xor x y) = b x + b y := by
  cases x <;> cases y <;> decide

theorem path_sum (pins : List Bool) (prev : Bool) :
    (∑ a : Fin pins.length → Bool, b (walk pins prev a)) = b (pathParity pins prev) := by
  induction pins generalizing prev with
  | nil =>
      haveI : Unique (Fin 0 → Bool) := ⟨⟨Fin.elim0⟩, fun _ => Subsingleton.elim _ _⟩
      simp [walk,pathParity]
  | cons p ps ih =>
      change (∑ a : Fin (ps.length+1) → Bool, b (walk (p :: ps) prev a)) = _
      rw [← (headTail ps.length).sum_comp (fun a => b (walk (p :: ps) prev a))]
      rw [Fintype.sum_prod_type]
      have h (x : Bool) (a : Fin ps.length → Bool) :
          walk (p :: ps) prev ((headTail ps.length) (x,a)) =
          (((!p || !x) && (prev || x)) && walk ps x a) := by
        let v : Fin (ps.length+1) → Bool := Fin.cons x a
        have hv : v 0 = x := by simp [v]
        change (((!p || !v 0) && (prev || v 0)) && walk ps (v 0) (v ∘ Fin.succ)) = _
        have ht : v ∘ Fin.succ = a := by
          funext i
          simp [v]
        rw [hv, ht]
      have hh (x : Bool) (a : Fin ps.length → Bool) :
          b (walk (p :: ps) prev ((headTail ps.length) (x,a))) =
            b ((!p || !x) && (prev || x)) * b (walk ps x a) := by
        rw [h, b_and]
      have hs : (∑ x : Bool, ∑ a : Fin ps.length → Bool,
          b (walk (p :: ps) prev ((headTail ps.length) (x,a)))) =
          ∑ x : Bool, b ((!p || !x) && (prev || x)) * b (pathParity ps x) := by
        apply sum_congr rfl
        intro x _
        simp only [hh]
        rw [← Finset.mul_sum, ih]
      rw [hs, Fintype.sum_bool, pathParity, b_xor]
      cases p <;> cases prev <;> cases pathParity ps false <;>
        cases pathParity ps true <;> simp [b]

theorem walk_iff (pins : List Bool) (prev : Bool) (a : Fin pins.length → Bool) :
    walk pins prev a = true ↔
      (∀ i, pins.get i = true → a i = false) ∧
      (∀ i, i.val = 0 → prev = true ∨ a i = true) ∧
      (∀ i j, i.val + 1 = j.val → a i = true ∨ a j = true) := by
  induction pins generalizing prev with
  | nil =>
      simp [walk]
  | cons p ps ih =>
      rw [walk, Bool.and_eq_true, Bool.and_eq_true, ih]
      constructor
      · rintro ⟨⟨hpin,hprev⟩,⟨hrest,hhead,hedge⟩⟩
        refine ⟨?_,?_,?_⟩
        · intro i
          cases i using Fin.cases with
          | zero => simpa [Bool.or_eq_true, or_comm, imp_iff_not_or] using hpin
          | succ i => exact hrest i
        · intro i hi
          cases i using Fin.cases with
          | zero => simpa [Bool.or_eq_true] using hprev
          | succ i => simp at hi
        · intro i j hij
          cases i using Fin.cases <;> cases j using Fin.cases
          · simp at hij
          · apply hhead
            simpa using hij.symm
          · simp at hij
          · apply hedge
            simp only [Fin.val_succ] at hij ⊢
            omega
      · rintro ⟨hpin,hprev,hedge⟩
        refine ⟨⟨?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
        · have h := hpin (0 : Fin (ps.length+1))
          simpa [Bool.or_eq_true, or_comm, imp_iff_not_or] using h
        · simpa [Bool.or_eq_true] using hprev (0 : Fin (ps.length+1)) rfl
        · intro i
          exact hpin i.succ
        · intro i hi
          exact hedge (0 : Fin (ps.length+1)) i.succ (by simp [hi])
        · intro i j hij
          exact hedge i.succ j.succ (by simp only [Fin.val_succ]; omega)

def allowed (pins : List Bool) : Finset (Fin pins.length) :=
  univ.filter fun i => pins.get i = false

theorem actual_path_anf (pins : List Bool) :
    anfOf (truth (pathEdges pins.length)) (allowed pins) = b (pathParity pins true) := by
  classical
  let f := truth (pathEdges pins.length)
  let g := fun T => if T ⊆ allowed pins then f T else 0
  have hs : anfOf f (allowed pins) = paritySum g univ ∅ := by
    unfold anfOf ClauseAddress.paritySum paritySum
    simp only [empty_union]
    symm
    calc
      (∑ T ∈ (univ : Finset (Fin pins.length)).powerset, g T) =
          ∑ T ∈ (allowed pins).powerset, g T := by
        symm
        apply sum_subset (powerset_mono.mpr (subset_univ _))
        intro T _ hT
        simp [g, mem_powerset.not.mp hT]
      _ = _ := by
        apply sum_congr rfl
        intro T hT
        simp [g,mem_powerset.mp hT]
  rw [show truth (pathEdges pins.length) = f from rfl, hs, ← path_sum]
  have hmap : (univ : Finset (Fin pins.length)).map (Equiv.refl _).toEmbedding = univ := by
    ext i
    simp
  rw [← hmap, parity_labeled]
  apply sum_congr rfl
  intro a _
  simp only [empty_union]
  have hm : (trueSet a).map (Equiv.refl _).toEmbedding = trueSet a := by
    ext i
    simp
  rw [hm]
  have hp : trueSet a ⊆ allowed pins ↔ ∀ i, pins.get i = true → a i = false := by
    constructor
    · intro h i hi
      cases ha : a i
      · rfl
      · have ha' := h ((mem_trueSet a i).mpr ha)
        have hh := (mem_filter.mp ha').2
        rw [hi] at hh
        contradiction
    · intro h i hi
      cases hp : pins.get i
      · exact mem_filter.mpr ⟨mem_univ _,hp⟩
      · simp [h i hp] at hi
  have he : Satisfies (pathEdges pins.length) (trueSet a) ↔
      ∀ i j, i.val + 1 = j.val → a i = true ∨ a j = true := by
    simp only [Satisfies, pathEdges, mem_filter, mem_univ, true_and, mem_trueSet]
    constructor
    · intro h i j
      exact h (i,j)
    · intro h p
      exact h p.1 p.2
  unfold g f truth bit b
  by_cases H : walk pins true a = true
  · have hh := (walk_iff pins true a).mp H
    simp [H,hp.mpr hh.1,he.mpr hh.2.2]
  · by_cases hpin : ∀ i, pins.get i = true → a i = false
    · have hne : ¬ ∀ i j : Fin pins.length, i.val + 1 = j.val → a i = true ∨ a j = true :=
        fun he => H ((walk_iff _ _ _).mpr ⟨hpin,fun _ _ => Or.inl rfl,he⟩)
      have hs' : ¬ Satisfies (pathEdges pins.length) (trueSet a) := fun he' => hne (he.mp he')
      simp [H,hp.mpr hpin,hs']
    · have hs' : ¬ trueSet a ⊆ allowed pins := fun hp' => hpin (hp.mp hp')
      simp [H,hs']

end CNFCompiler
