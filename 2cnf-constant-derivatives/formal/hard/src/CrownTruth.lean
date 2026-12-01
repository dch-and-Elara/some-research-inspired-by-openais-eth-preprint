import CrownANF
import Mathlib.Data.Finset.Prod
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-! Truth realization of Appendix A.2 over all Boolean assignments. A set
represents the coordinates assigned one. -/

open Finset
open scoped BigOperators

namespace Crown

def bit (P : Prop) [Decidable P] : Bit := if P then 1 else 0

def eval {α : Type*} (q : ANF α) (U : Finset α) : Bit :=
  ∑ A ∈ U.powerset, q A

private def evalSplit {α β : Type*} (q : Finset α → Finset β → Bit)
    (U : Finset α) (V : Finset β) : Bit :=
  ∑ A ∈ U.powerset, ∑ B ∈ V.powerset, q A B

theorem eval_delta {α : Type*} [DecidableEq α] (A U : Finset α) :
    eval (delta A) U = bit (A ⊆ U) := by
  classical
  by_cases hm : A ∈ U.powerset
  · rw [eval, sum_eq_single_of_mem A hm]
    · simp [delta, bit, mem_powerset.mp hm]
    · intro B _ hBA
      exact if_neg hBA
  · rw [eval, show bit (A ⊆ U) = 0 from if_neg (fun h => hm (mem_powerset.mpr h))]
    apply sum_eq_zero
    intro B hB
    change delta A B = 0
    exact if_neg (fun h : B = A => hm (by simpa [h] using hB))

private theorem eval_add {α : Type*} (p q : ANF α) (U : Finset α) :
    eval (fun A => p A + q A) U = eval p U + eval q U := by
  simp [eval, sum_add_distrib]

private theorem eval_sum {α ι : Type*} [Fintype ι] (p : ι → ANF α) (U : Finset α) :
    eval (fun A => ∑ i, p i A) U = ∑ i, eval (p i) U := by
  exact sum_comm

private theorem evalSplit_add {α β : Type*} (p q : Finset α → Finset β → Bit)
    (U : Finset α) (V : Finset β) :
    evalSplit (fun A B => p A B + q A B) U V = evalSplit p U V + evalSplit q U V := by
  simp [evalSplit, sum_add_distrib]

private theorem evalSplit_mul {α β : Type*} (p : ANF α) (q : ANF β)
    (U : Finset α) (V : Finset β) :
    evalSplit (fun A B => p A * q B) U V = eval p U * eval q V := by
  simp only [evalSplit, eval, ← mul_sum, ← sum_mul]

private theorem evalSplit_sum {α β ι : Type*} [Fintype ι]
    (p : ι → Finset α → Finset β → Bit) (U : Finset α) (V : Finset β) :
    evalSplit (fun A B => ∑ i, p i A B) U V = ∑ i, evalSplit (p i) U V := by
  unfold evalSplit
  calc
    _ = ∑ A ∈ U.powerset, ∑ i, ∑ B ∈ V.powerset, p i A B :=
      sum_congr rfl fun _ _ => sum_comm
    _ = _ := sum_comm

variable {Y I : Type*} [Fintype Y] [Fintype I] [DecidableEq Y] [DecidableEq I]

omit [Fintype Y] [Fintype I] [DecidableEq Y] [DecidableEq I] in
private theorem eval_disjSum (c : Finset Y → Finset I → Bit)
    (U : Finset Y) (V : Finset I) :
    eval (fun S => c S.toLeft S.toRight) (U.disjSum V) = evalSplit c U V := by
  classical
  rw [eval, evalSplit, ← sum_product U.powerset V.powerset (fun p => c p.1 p.2)]
  refine sum_bij (fun S _ => (S.toLeft, S.toRight)) ?_ ?_ ?_ ?_
  · intro S hS
    obtain ⟨h1, h2⟩ := subset_disjSum.mp (mem_powerset.mp hS)
    exact mem_product.mpr ⟨mem_powerset.mpr h1, mem_powerset.mpr h2⟩
  · intro S _ T _ he
    change (S.toLeft, S.toRight) = (T.toLeft, T.toRight) at he
    rw [← toLeft_disjSum_toRight (u := S), ← toLeft_disjSum_toRight (u := T)]
    exact congrArg (fun p : Finset Y × Finset I => p.1.disjSum p.2) he
  · intro s hs
    obtain ⟨h1, h2⟩ := mem_product.mp hs
    refine ⟨s.1.disjSum s.2, mem_powerset.mpr (subset_disjSum.mpr ?_), ?_⟩
    · simpa using And.intro (mem_powerset.mp h1) (mem_powerset.mp h2)
    · simp
  · intro S _
    rfl

/-- Evaluation of the expanded polynomial (9), before simplifying each row. -/
theorem eval_expanded (h : I ↪ Y) (q : ANF Y) (U : Finset Y) (V : Finset I) :
    eval (coeff h q) (U.disjSum V) =
      (eval q U + ∑ i : I, bit (univ.erase (h i) ⊆ U)) * bit (univ ⊆ V) +
      bit (univ ⊆ U) +
      ∑ i : I, (bit (univ.erase (h i) ⊆ U) + bit (univ ⊆ U)) * bit (univ.erase i ⊆ V) := by
  change eval (fun S => splitCoeff h q S.toLeft S.toRight) (U.disjSum V) = _
  rw [eval_disjSum]
  unfold splitCoeff
  simp only [evalSplit_add, evalSplit_mul, evalSplit_sum, eval_sum, eval_add,
    eval_delta, empty_subset, bit, if_pos, mul_one]

omit [Fintype Y] [Fintype I] in
private theorem add_self_bit (b : Bit) : b + b = 0 := by
  rw [← two_mul]
  exact zero_mul b

theorem eval_all_markers (h : I ↪ Y) (q : ANF Y) (U : Finset Y)
    (hodd : Odd (Fintype.card I)) :
    eval (coeff h q) (U.disjSum univ) = eval q U := by
  have hcard : (Fintype.card I : Bit) = 1 := by
    rw [← Nat.cast_one (R := Bit), ZMod.natCast_eq_natCast_iff']
    exact Nat.odd_iff.mp hodd
  rw [eval_expanded]
  simp only [subset_univ, bit, if_true, mul_one, sum_add_distrib, sum_const, card_univ,
    nsmul_eq_mul, hcard, one_mul]
  let P := bit (univ ⊆ U)
  let W := ∑ i : I, bit (univ.erase (h i) ⊆ U)
  change (eval q U + W) + P + (W + P) = eval q U
  calc
    _ = eval q U + ((W + W) + (P + P)) := by ring
    _ = _ := by rw [add_self_bit, add_self_bit, zero_add, add_zero]

private theorem erase_subset_erase_iff (i j : I) :
    (univ : Finset I).erase i ⊆ univ.erase j ↔ i = j := by
  constructor
  · intro hsub
    by_contra hne
    have hh := hsub (mem_erase.mpr ⟨Ne.symm hne, mem_univ j⟩)
    exact (mem_erase.mp hh).1 rfl
  · rintro rfl
    exact Subset.rfl

theorem eval_one_marker_zero (h : I ↪ Y) (q : ANF Y) (U : Finset Y) (i : I) :
    eval (coeff h q) (U.disjSum (univ.erase i)) = bit (univ.erase (h i) ⊆ U) := by
  have hfull : ¬ (univ : Finset I) ⊆ univ.erase i :=
    fun he => (mem_erase.mp (he (mem_univ i))).1 rfl
  rw [eval_expanded]
  simp only [bit, if_neg hfull, mul_zero, zero_add, erase_subset_erase_iff, mul_ite, mul_one]
  rw [sum_eq_single_of_mem i (mem_univ _)]
  · simp only [if_true]
    rw [add_comm (if (univ : Finset Y) ⊆ U then 1 else 0), add_assoc, add_self_bit, add_zero]
  · intro j _ hji
    simp [hji]

theorem eval_many_markers_zero (h : I ↪ Y) (q : ANF Y) (U : Finset Y) (V : Finset I)
    (hmany : ∀ i : I, ¬ univ.erase i ⊆ V) (hfull : ¬ univ ⊆ V) :
    eval (coeff h q) (U.disjSum V) = bit (univ ⊆ U) := by
  simp [eval_expanded, bit, hfull, hmany]

/-- Satisfaction of a positive binary clause set. -/
def Satisfies {α : Type*} (E : Finset (α × α)) (U : Finset α) : Prop :=
  ∀ a ∈ E, a.1 ∈ U ∨ a.2 ∈ U

def DistinctEdges {α : Type*} (E : Finset (α × α)) : Prop :=
  ∀ a ∈ E, a.1 ≠ a.2

/-- The exact positive 2CNF construction (4). -/
def edges (h : I ↪ Y) (E : Finset (Y × Y)) : Finset ((Y ⊕ I) × (Y ⊕ I)) :=
  (E.image fun a => (Sum.inl a.1, Sum.inl a.2)) ∪
    (((univ : Finset I).product (univ : Finset Y)).filter fun a => a.2 ≠ h a.1).image
      (fun a => (Sum.inl a.2, Sum.inr a.1))

theorem edges_distinct (h : I ↪ Y) {E : Finset (Y × Y)} (he : DistinctEdges E) :
    DistinctEdges (edges h E) := by
  intro a ha
  rcases mem_union.mp ha with ha | ha
  · obtain ⟨b, hb, rfl⟩ := mem_image.mp ha
    simpa using he b hb
  · obtain ⟨b, _, rfl⟩ := mem_image.mp ha
    exact Sum.inl_ne_inr

private theorem satisfies_edges (h : I ↪ Y) (E : Finset (Y × Y))
    (U : Finset Y) (V : Finset I) :
    Satisfies (edges h E) (U.disjSum V) ↔
      Satisfies E U ∧ ∀ i : I, i ∉ V → univ.erase (h i) ⊆ U := by
  constructor
  · intro H
    refine ⟨fun a ha => ?_, fun i hi y hy => ?_⟩
    · have he := H ((Sum.inl a.1 : Y ⊕ I), Sum.inl a.2) (mem_union_left _ (mem_image_of_mem _ ha))
      simpa using he
    · have hmem : ((Sum.inl y : Y ⊕ I), Sum.inr i) ∈ edges h E := by
        apply mem_union_right
        exact mem_image.mpr ⟨(i, y), mem_filter.mpr
          ⟨mem_product.mpr ⟨mem_univ _, mem_univ _⟩, (mem_erase.mp hy).1⟩, rfl⟩
      simpa [hi] using H _ hmem
  · rintro ⟨hE, hc⟩ a ha
    rcases mem_union.mp ha with ha | ha
    · obtain ⟨b, hb, rfl⟩ := mem_image.mp ha
      simpa using hE b hb
    · obtain ⟨b, hb, rfl⟩ := mem_image.mp ha
      simp only [inl_mem_disjSum, inr_mem_disjSum]
      by_cases hi : b.1 ∈ V
      · exact Or.inr hi
      · exact Or.inl (hc b.1 hi (mem_erase.mpr ⟨(mem_filter.mp hb).2, mem_univ _⟩))

private theorem satisfies_if_all_but_one {E : Finset (Y × Y)} (he : DistinctEdges E)
    {U : Finset Y} {y : Y} (hu : univ.erase y ⊆ U) : Satisfies E U := by
  intro a ha
  by_cases hn : a.1 = y
  · exact Or.inr (hu (mem_erase.mpr ⟨fun h => he a ha (hn.trans h.symm), mem_univ _⟩))
  · exact Or.inl (hu (mem_erase.mpr ⟨hn, mem_univ _⟩))

/-- Semantic interface: the old ANF must realize Q on every Boolean assignment.
Its coefficients may be supplied by any compiler. Odd helper count is used
in the all-one marker row. -/
theorem realizes_positive_crown (h : I ↪ Y) (q : ANF Y) (E : Finset (Y × Y))
    (hodd : Odd (Fintype.card I)) (he : DistinctEdges E)
    (hq : ∀ U, eval q U = @bit (Satisfies E U) (Classical.propDecidable _))
    (W : Finset (Y ⊕ I)) :
    eval (coeff h q) W = @bit (Satisfies (edges h E) W) (Classical.propDecidable _) := by
  classical
  let U := W.toLeft
  let V := W.toRight
  have hW : W = U.disjSum V := (toLeft_disjSum_toRight (u := W)).symm
  rw [hW]
  by_cases hfull : V = univ
  · rw [hfull, eval_all_markers h q U hodd, hq U]
    have hh := satisfies_edges h E U (univ : Finset I)
    have hiff : Satisfies (edges h E) (U.disjSum (univ : Finset I)) ↔ Satisfies E U := by
      simpa using hh
    simp [bit, hiff]
  · by_cases hone : ∃ i : I, V = univ.erase i
    · obtain ⟨i, hi⟩ := hone
      rw [hi, eval_one_marker_zero]
      have hiff : Satisfies (edges h E) (U.disjSum (univ.erase i)) ↔ univ.erase (h i) ⊆ U := by
        rw [satisfies_edges]
        constructor
        · exact fun hh => hh.2 i (by simp)
        · intro hh
          refine ⟨satisfies_if_all_but_one he hh, fun j hj => ?_⟩
          have hji : j = i := by simpa using hj
          simpa [hji] using hh
      simp [bit, hiff]
    · have hf : ¬ (univ : Finset I) ⊆ V := fun hs => hfull (Subset.antisymm (subset_univ _) hs)
      have hm (i : I) : ¬ (univ : Finset I).erase i ⊆ V := by
        intro hh
        by_cases hi : i ∈ V
        · apply hf
          intro j _
          by_cases hj : j = i
          · simpa [hj] using hi
          · exact hh (mem_erase.mpr ⟨hj, mem_univ _⟩)
        · apply hone
          exact ⟨i, Subset.antisymm (fun j hj =>
            mem_erase.mpr ⟨fun hji => hi (hji ▸ hj), mem_univ _⟩) hh⟩
      rw [eval_many_markers_zero h q U V hm hf]
      have hiff : Satisfies (edges h E) (U.disjSum V) ↔ univ ⊆ U := by
        rw [satisfies_edges]
        constructor
        · rintro ⟨_, hc⟩ y _
          have hex : ∃ i : I, i ∉ V := by
            by_contra! hn
            exact hf (fun i _ => hn i)
          obtain ⟨i, hi⟩ := hex
          by_cases hy : y = h i
          · have hex' : ∃ j : I, j ≠ i ∧ j ∉ V := by
              by_contra! hn
              exact hm i (fun j hj => hn j (mem_erase.mp hj).1)
            obtain ⟨j, hji, hj⟩ := hex'
            exact hc j hj (mem_erase.mpr ⟨fun hef => hji (h.injective (hef.symm.trans hy)), mem_univ _⟩)
          · exact hc i hi (mem_erase.mpr ⟨hy, mem_univ _⟩)
        · intro hu
          exact ⟨fun a _ => Or.inl (hu (mem_univ a.1)), fun _ _ => (subset_univ _).trans hu⟩
      simp [bit, hiff]

end Crown

