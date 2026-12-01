import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.ZMod.Basic

namespace CrownGadget

open scoped BigOperators

abbrev F₂ := ZMod 2
abbrev HelperState := Fin 3 → Bool
abbrev Vertex (α ι : Type*) := α ⊕ (ι × Fin 3)

structure Rectangle (α : Type*) where
  left : Finset α
  right : Finset α

variable {α ι : Type*}

def holdsOr (a b : Bool) : Prop := a = true ∨ b = true

def allTrue (s : α → Bool) (L : Finset α) : Prop :=
  ∀ x ∈ L, s x = true

def Rectangle.satisfies (r : Rectangle α) (s : α → Bool) : Prop :=
  ∀ x ∈ r.left, ∀ y ∈ r.right, holdsOr (s x) (s y)

theorem rectangle_sat_iff (r : Rectangle α) (s : α → Bool) :
    r.satisfies s ↔ allTrue s r.left ∨ allTrue s r.right := by
  classical
  constructor
  · intro h
    by_cases hl : allTrue s r.left
    · exact Or.inl hl
    · refine Or.inr (fun y hy => ?_)
      by_contra hn
      exact hl fun x hx => (h x hx y hy).resolve_right hn
  · rintro (hl | hr) x hx y hy
    · exact Or.inl (hl x hx)
    · exact Or.inr (hr y hy)

noncomputable def indicator (P : Prop) : F₂ := open Classical in
  if P then 1 else 0

def bit (b : Bool) : F₂ := if b then 1 else 0

@[simp] theorem indicator_bool (b : Bool) : indicator (b = true) = bit b := by
  cases b <;> simp [indicator, bit]

private def core (l r : Bool) (h : HelperState) : Bool :=
  (l || h 0) && (h 0 || h 1) && (h 1 || h 2) && (h 2 || r)

private theorem core_parity (l r : Bool) :
    (∑ h : HelperState, bit (core l r h)) = bit (l || r) := by
  cases l <;> cases r <;> decide

private theorem side_sat_iff (s : α → Bool) (L : Finset α) (a : Bool) :
    (∀ x ∈ L, holdsOr (s x) a) ↔ allTrue s L ∨ a = true := by
  cases a <;> simp [holdsOr, allTrue]

/-- Slots 0, 1, 2 are the helpers a, c, b, respectively. -/
def localSat (r : Rectangle α) (s : α → Bool) (h : HelperState) : Prop :=
  (∀ x ∈ r.left, holdsOr (s x) (h 0)) ∧
    holdsOr (h 0) (h 1) ∧ holdsOr (h 1) (h 2) ∧
    (∀ y ∈ r.right, holdsOr (h 2) (s y))

/-- Summing the three private helpers gives the biclique, pointwise in the
boundary assignment, even for empty or overlapping boundary sets. -/
theorem local_gadget_parity (r : Rectangle α) (s : α → Bool) :
    (∑ h : HelperState, indicator (localSat r s h)) = indicator (r.satisfies s) := by
  classical
  let l := decide (allTrue s r.left)
  let t := decide (allTrue s r.right)
  have hr (h : HelperState) :
      (∀ y ∈ r.right, holdsOr (h 2) (s y)) ↔ h 2 = true ∨ allTrue s r.right := by
    simpa only [holdsOr, or_comm] using side_sat_iff s r.right (h 2)
  have hlocal (h : HelperState) : localSat r s h ↔ core l t h = true := by
    rw [localSat, side_sat_iff, hr]
    simp only [core, l, t, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, holdsOr, and_assoc]
  have hrect : r.satisfies s ↔ (l || t) = true := by
    rw [rectangle_sat_iff]
    simp [l, t]
  simp_rw [show ∀ h, localSat r s h = (core l t h = true) from fun h => propext (hlocal h),
    propext hrect, indicator_bool]
  exact core_parity l t

theorem product_indicator [Fintype ι] (P : ι → Prop) :
    (∏ i, indicator (P i)) = indicator (∀ i, P i) := by
  classical
  by_cases h : ∀ i, P i
  · simp [indicator, h]
  · obtain ⟨i, hi⟩ := not_forall.mp h
    rw [show indicator (∀ i, P i) = 0 by simp [indicator, h]]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [indicator, hi])

/-- All helpers are indexed by their own rectangle, so the joint parity
sum factors despite overlap of the original-variable sets. -/
theorem disjoint_helpers_factor [Fintype ι] [DecidableEq ι] (R : ι → Rectangle α) (s : α → Bool) :
    (∑ h : ι → HelperState, indicator (∀ i, localSat (R i) s (h i))) =
      indicator (∀ i, (R i).satisfies s) := by
  classical
  calc
    _ = ∑ h : ι → HelperState, ∏ i, indicator (localSat (R i) s (h i)) :=
      Finset.sum_congr rfl fun h _ => (product_indicator _).symm
    _ = ∏ i, ∑ h : HelperState, indicator (localSat (R i) s h) :=
      (Fintype.prod_sum (fun (i : ι) (a : HelperState) => indicator (localSat (R i) s a))).symm
    _ = ∏ i, indicator ((R i).satisfies s) :=
      Finset.prod_congr rfl fun i _ => local_gadget_parity (R i) s
    _ = _ := product_indicator _

def Satisfies (E : α → α → Prop) (s : α → Bool) : Prop :=
  ∀ ⦃x y⦄, E x y → holdsOr (s x) (s y)

def UnionEdge (R : ι → Rectangle α) (x y : α) : Prop :=
  ∃ i, x ∈ (R i).left ∧ y ∈ (R i).right

/-- Every constructor is a positive binary clause with a fresh helper
from the indicated rectangle. -/
inductive GadgetEdge (R : ι → Rectangle α) : Vertex α ι → Vertex α ι → Prop
  | fromLeft (i : ι) (x : α) (hx : x ∈ (R i).left) :
      GadgetEdge R (.inl x) (.inr (i, 0))
  | firstLink (i : ι) : GadgetEdge R (.inr (i, 0)) (.inr (i, 1))
  | secondLink (i : ι) : GadgetEdge R (.inr (i, 1)) (.inr (i, 2))
  | toRight (i : ι) (y : α) (hy : y ∈ (R i).right) :
      GadgetEdge R (.inr (i, 2)) (.inl y)

def extend (s : α → Bool) (h : ι → HelperState) : Vertex α ι → Bool :=
  Sum.elim s (fun z => h z.1 z.2)

theorem gadget_satisfies_iff (R : ι → Rectangle α) (s : α → Bool) (h : ι → HelperState) :
    Satisfies (GadgetEdge R) (extend s h) ↔ ∀ i, localSat (R i) s (h i) := by
  constructor
  · intro hs i
    exact ⟨fun x hx => hs (.fromLeft i x hx), hs (.firstLink i), hs (.secondLink i),
      fun y hy => hs (.toRight i y hy)⟩
  · intro hs x y e
    cases e with
    | fromLeft i x hx => exact (hs i).1 x hx
    | firstLink i => exact (hs i).2.1
    | secondLink i => exact (hs i).2.2.1
    | toRight i y hy => exact (hs i).2.2.2 y hy

theorem union_satisfies_iff (R : ι → Rectangle α) (s : α → Bool) :
    Satisfies (UnionEdge R) s ↔ ∀ i, (R i).satisfies s := by
  constructor
  · intro h i x hx y hy
    exact h ⟨i, hx, hy⟩
  · rintro h x y ⟨i, hx, hy⟩
    exact h i x hx y hy

/-- Exact pointwise parity identity for the actual positive clauses, with
any unchanged boundary condition conjoined on both sides. -/
theorem replacement_parity [Fintype ι] [DecidableEq ι] (R : ι → Rectangle α) (s : α → Bool) (P : Prop) :
    (∑ h : ι → HelperState, indicator (P ∧ Satisfies (GadgetEdge R) (extend s h))) =
      indicator (P ∧ Satisfies (UnionEdge R) s) := by
  classical
  by_cases hp : P
  · simp only [hp, true_and, gadget_satisfies_iff, union_satisfies_iff]
    exact disjoint_helpers_factor R s
  · simp [indicator, hp]

theorem gadget_edge_distinct (R : ι → Rectangle α) {x y : Vertex α ι}
    (e : GadgetEdge R x y) : x ≠ y := by
  cases e <;> simp

theorem gadget_edge_has_helper (R : ι → Rectangle α) {x y : Vertex α ι}
    (e : GadgetEdge R x y) : (∃ z, x = .inr z) ∨ (∃ z, y = .inr z) := by
  cases e <;> simp

end CrownGadget
