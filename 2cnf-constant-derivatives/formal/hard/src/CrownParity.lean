import CrownTruth
import CrownDecision

/-! Parity derivatives of the actual clause-list truth function, and the
decision transfer for bounded constant-one and constant-zero derivatives. -/

open Finset
open scoped BigOperators

namespace Crown

section Parity
variable {α : Type*} [DecidableEq α]

/-- The parity over completions of an outside true-set U; the completion
semantics uses U disjoint from S. -/
def paritySum (f : Finset α → Bit) (S U : Finset α) : Bit :=
  ∑ T ∈ S.powerset, f (U ∪ T)

private theorem sum_powerset_insert (f : Finset α → Bit) {S : Finset α} {a : α}
    (ha : a ∉ S) :
    (∑ T ∈ (insert a S).powerset, f T) =
      (∑ T ∈ S.powerset, f T) + ∑ T ∈ S.powerset, f (insert a T) := by
  have hd : Disjoint S.powerset (S.powerset.image (insert a)) := by
    apply disjoint_left.mpr
    intro T ht hm
    obtain ⟨B, _, h⟩ := mem_image.mp hm
    have haT : a ∈ T := h ▸ mem_insert_self a B
    exact ha (mem_powerset.mp ht haT)
  rw [powerset_insert, sum_union hd, sum_image]
  intro T ht R hr hTR
  have hnT := notMem_of_mem_powerset_of_notMem ht ha
  have hnR := notMem_of_mem_powerset_of_notMem hr ha
  simpa [erase_insert hnT, erase_insert hnR] using congrArg (fun A : Finset α => A.erase a) hTR

private theorem add_self_zero_bit (b : Bit) : b + b = 0 := by
  rw [← two_mul]
  exact zero_mul b

private theorem eval_diff_one (q : ANF α) {a : α} {U : Finset α} (ha : a ∉ U) :
    eval q U + eval q (insert a U) = eval (fun T => q (insert a T)) U := by
  simp only [eval, sum_powerset_insert q ha, ← add_assoc, add_self_zero_bit, zero_add]

/-- On a disjoint outside assignment, the surviving coefficients are exactly
those of supports containing the differentiation set. -/
theorem parity_eval (q : ANF α) (S U : Finset α) (hd : Disjoint S U) :
    paritySum (eval q) S U = eval (fun T => q (T ∪ S)) U := by
  induction S using Finset.induction_on generalizing U with
  | empty => simp [paritySum]
  | @insert a S ha ih =>
    have ⟨haU, hSU⟩ := disjoint_insert_left.mp hd
    have hSaU : Disjoint S (insert a U) := disjoint_insert_right.mpr ⟨ha, hSU⟩
    have hsum : paritySum (eval q) (insert a S) U =
        paritySum (eval q) S U + paritySum (eval q) S (insert a U) := by
      simp only [paritySum, sum_powerset_insert _ ha, union_insert, insert_union]
    rw [hsum, ih U hSU, ih (insert a U) hSaU, eval_diff_one _ haU]
    simp only [insert_union, union_insert]

/-- Uniqueness of the multilinear coefficients on the Boolean lattice
of outside coordinates. -/
private theorem coeff_eq_on_disjoint_of_eval_eq (q r : ANF α) (S : Finset α)
    (h : ∀ U, Disjoint S U → eval q U = eval r U) (U : Finset α)
    (hU : Disjoint S U) : q U = r U := by
  classical
  refine Finset.strongInductionOn (p := fun T => Disjoint S T → q T = r T) U ?_ hU
  intro U ih hU
  have hmem : U ∈ U.powerset := mem_powerset.mpr Subset.rfl
  have hsm : (∑ T ∈ U.powerset.erase U, q T) = ∑ T ∈ U.powerset.erase U, r T := by
    apply sum_congr rfl
    intro T hT
    have hsub := mem_powerset.mp (mem_of_mem_erase hT)
    exact ih T (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, (mem_erase.mp hT).1⟩)
      (hU.mono_right hsub)
  have hh := h U hU
  unfold eval at hh
  rw [← sum_erase_add _ _ hmem, ← sum_erase_add _ _ hmem, hsm] at hh
  exact add_left_cancel hh

private theorem eval_const_coeff (v : Bit) (U : Finset α) :
    eval (fun T => if T = ∅ then v else 0) U = v := by
  rw [eval, sum_eq_single_of_mem ∅ (mem_powerset.mpr (empty_subset U))]
  · simp
  · intro b _ hb
    exact if_neg hb

theorem parity_const_iff (q : ANF α) (S : Finset α) (v : Bit) :
    (∀ U, Disjoint S U → paritySum (eval q) S U = v) ↔
      ∀ B, S ⊆ B → q B = if B = S then v else 0 := by
  constructor
  · intro H B hB
    let R := B \ S
    have hR : Disjoint S R := disjoint_sdiff
    have hcoeff := coeff_eq_on_disjoint_of_eval_eq (fun T => q (T ∪ S))
      (fun T => if T = ∅ then v else 0) S (fun U hu => by
        rw [eval_const_coeff, ← parity_eval q S U hu]
        exact H U hu) R hR
    have hRB : R ∪ S = B := sdiff_union_of_subset hB
    change q (R ∪ S) = (if R = ∅ then v else 0) at hcoeff
    rw [hRB] at hcoeff
    have hzero : R = ∅ ↔ B = S := by
      change B \ S = ∅ ↔ B = S
      rw [sdiff_eq_empty_iff_subset]
      exact ⟨fun hh => Subset.antisymm hh hB, fun he => he ▸ Subset.rfl⟩
    simpa [hzero] using hcoeff
  · intro H U hu
    rw [parity_eval q S U hu, ← eval_const_coeff v U]
    apply sum_congr rfl
    intro T hT
    have hST : S ⊆ T ∪ S := subset_union_right
    have hcond : T ∪ S = S ↔ T = ∅ := by
      constructor
      · intro h
        apply eq_empty_iff_forall_notMem.mpr
        intro a ha
        have hs : a ∈ S := h ▸ mem_union_left S ha
        exact disjoint_left.mp hu hs (mem_powerset.mp hT ha)
      · rintro rfl
        simp
    change q (T ∪ S) = (if T = ∅ then v else 0)
    simp only [H _ hST, hcond]

private theorem bit_eq_one_of_ne_zero {b : Bit} (hb : b ≠ 0) : b = 1 :=
  (by decide : ∀ b : Bit, b ≠ 0 → b = 1) b hb

/-- The semantic constant-one test from Lemma 2.1. Nonemptiness, as used
by BCD, is imposed in the decision statement. -/
theorem constant_one_iff_maximal (q : ANF α) (S : Finset α) :
    (∀ U, Disjoint S U → paritySum (eval q) S U = 1) ↔ Maximal q S := by
  rw [parity_const_iff]
  constructor
  · intro H
    have hs : q S = 1 := by simpa using H S Subset.rfl
    refine ⟨hs ▸ one_ne_zero, fun B hb hn => ?_⟩
    by_contra hne
    exact hn (by simpa [hne] using H B hb)
  · intro H B hb
    by_cases he : B = S
    · subst B
      simpa using bit_eq_one_of_ne_zero H.1
    · have hn : q B = 0 := by
        by_contra hz
        exact he (H.2 B hb hz)
      simp [hn, he]

theorem constant_zero_iff_noCover (q : ANF α) (S : Finset α) :
    (∀ U, Disjoint S U → paritySum (eval q) S U = 0) ↔ NoCover q S := by
  rw [parity_const_iff]
  simp [NoCover]

end Parity

/-- Truth function of the explicitly constructed positive clause list. -/
noncomputable def truth {α : Type*} (E : Finset (α × α)) (W : Finset α) : Bit :=
  @bit (Satisfies E W) (Classical.propDecidable _)

def BoundedDerivative {α : Type*} [DecidableEq α]
    (f : Finset α → Bit) (v : Bit) (k : ℕ) : Prop :=
  ∃ S, S.Nonempty ∧ (∀ U, Disjoint S U → paritySum f S U = v) ∧ S.card ≤ k

variable {Y I : Type*} [Fintype Y] [Fintype I] [DecidableEq Y] [DecidableEq I]

omit [Fintype Y] [DecidableEq I] in
/-- Projecting out the helper set gives the public ANF on every outside assignment. -/
theorem project_realizes_helper_derivative (h : I ↪ Y) (q : ANF Y) {U : Finset Y}
    (hu : Disjoint (helpers h) U) :
    paritySum (eval q) (helpers h) U = eval (project h q) U := by
  rw [parity_eval q _ _ hu]
  apply sum_congr rfl
  intro T hT
  have hdis := (hu.mono_right (mem_powerset.mp hT)).symm
  simp [project, hdis]

/-- Lemma 5.2 for the actual positive crown formula. -/
theorem positive_crown_certificates {h : I ↪ Y} {q : ANF Y} {E : Finset (Y × Y)} {d : Y}
    (hi : 3 ≤ Fintype.card I) (hodd : Odd (Fintype.card I)) (hd : Fresh h q d)
    (he : DistinctEdges E) (hq : ∀ U, eval q U = truth E U) (S : Finset (Y ⊕ I)) :
    (∀ U, Disjoint S U → paritySum (truth (edges h E)) S U = 1) ↔
      (∃ A, Maximal q A ∧ helpers h ⊆ A ∧ S = lift A) ∨ Guard h S := by
  have hreal : eval (coeff h q) = truth (edges h E) :=
    funext (realizes_positive_crown h q E hodd he hq)
  rw [← hreal, constant_one_iff_maximal]
  exact maximal_support_iff (by omega) hd S

/-- Every variable of the positive crown is essential. Any variable lies in
a marker guard that omits a different coordinate. -/
theorem positive_crown_essential {h : I ↪ Y} {q : ANF Y} {E : Finset (Y × Y)}
    (hi : 3 ≤ Fintype.card I) (hodd : Odd (Fintype.card I))
    (he : DistinctEdges E) (hq : ∀ U, eval q U = truth E U) (a : Y ⊕ I) :
    ∃ U, a ∉ U ∧ truth (edges h E) U ≠ truth (edges h E) (insert a U) := by
  classical
  by_contra! hconstant
  have hreal : eval (coeff h q) = truth (edges h E) :=
    funext (realizes_positive_crown h q E hodd he hq)
  have hzero : NoCover (coeff h q) {a} := by
    apply (constant_zero_iff_noCover _ _).mp
    intro U hu
    rw [hreal]
    have haU := disjoint_singleton_left.mp hu
    calc
      paritySum (truth (edges h E)) {a} U =
          truth (edges h E) U + truth (edges h E) (insert a U) := by
        simpa [paritySum, union_insert] using sum_powerset_insert
          (fun T => truth (edges h E) (U ∪ T)) (S := ∅) (a := a) (notMem_empty _)
      _ = 0 := by rw [hconstant U haU, add_self_zero_bit]
  have hex : ∃ i : I, a ≠ Sum.inr i := by
    cases a with
    | inl x =>
      obtain ⟨i⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card I)
      exact ⟨i, Sum.inl_ne_inr⟩
    | inr j =>
      obtain ⟨i, _, hij⟩ := exists_mem_ne (s := (univ : Finset I))
        (by simpa using (by omega : 1 < Fintype.card I)) j
      exact ⟨i, fun hEq => hij (Sum.inr.inj hEq).symm⟩
  obtain ⟨i, hi'⟩ := hex
  have ham : a ∈ markerGuard Y i := by simp [hi']
  have hh := hzero _ (singleton_subset_iff.mpr ham)
  rw [markerGuard_supported h q (by omega) i] at hh
  exact one_ne_zero hh

/-- Exact decision transfer for the actual positive crown at every budget.
The first alternative is the guard family. -/
theorem positive_crown_bcd_all_budgets {h : I ↪ Y} {q : ANF Y} {E : Finset (Y × Y)} {d : Y}
    (hi : 3 ≤ Fintype.card I) (hodd : Odd (Fintype.card I)) (hd : Fresh h q d)
    (he : DistinctEdges E) (hq : ∀ U, eval q U = truth E U) (k : ℕ) :
    BoundedDerivative (truth (edges h E)) 1 k ↔
      Fintype.card (Y ⊕ I) - 1 ≤ k ∨
      ∃ A, Maximal (project h q) A ∧ 2 * Fintype.card I + A.card ≤ k := by
  have hreal : eval (coeff h q) = truth (edges h E) :=
    funext (realizes_positive_crown h q E hodd he hq)
  rw [← hreal, BoundedDerivative]
  simp_rw [constant_one_iff_maximal]
  exact exact_decision_iff (by omega) hd k

/-- Below the guard budget the projected source alone determines the answer. -/
theorem positive_crown_bcd_iff {h : I ↪ Y} {q : ANF Y} {E : Finset (Y × Y)} {d : Y}
    (hi : 3 ≤ Fintype.card I) (hodd : Odd (Fintype.card I)) (hd : Fresh h q d)
    (he : DistinctEdges E) (hq : ∀ U, eval q U = truth E U)
    {k : ℕ} (hk : k < Fintype.card (Y ⊕ I) - 1) :
    BoundedDerivative (truth (edges h E)) 1 k ↔
      ∃ A, Maximal (project h q) A ∧ 2 * Fintype.card I + A.card ≤ k :=
  (positive_crown_bcd_all_budgets hi hodd hd he hq k).trans
    (or_iff_right (not_le_of_gt hk))

theorem positive_crown_zero_iff {h : I ↪ Y} {q : ANF Y} {E : Finset (Y × Y)} {d : Y}
    (hi : 3 ≤ Fintype.card I) (hodd : Odd (Fintype.card I)) (hd : Fresh h q d)
    (he : DistinctEdges E) (hq : ∀ U, eval q U = truth E U) (k : ℕ) :
    BoundedDerivative (truth (edges h E)) 0 k ↔
      ∃ A, Disjoint A (helpers h) ∧ NoCover (project h q) A ∧
        2 * Fintype.card I + A.card ≤ k := by
  have hreal : eval (coeff h q) = truth (edges h E) :=
    funext (realizes_positive_crown h q E hodd he hq)
  rw [← hreal, BoundedDerivative]
  simp_rw [constant_zero_iff_noCover]
  exact zero_decision_iff (by omega) hd k

end Crown

