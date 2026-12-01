import CrownANF

/-! Exact budget transfer for maximal supports and uncovered sets. -/

open Finset

namespace Crown

variable {Y I : Type*} [Fintype Y] [Fintype I] [DecidableEq Y] [DecidableEq I]

/-- Helper deletion in the ANF. Coefficients outside the public coordinate
type, represented here by sets that meet the helper set, are set to zero. -/
def project (h : I ↪ Y) (q : ANF Y) : ANF Y :=
  fun A => if Disjoint A (helpers h) then q (A ∪ helpers h) else 0

omit [Fintype Y] [DecidableEq I] in
private theorem union_deletion {h : I ↪ Y} {A : Finset Y} (hA : helpers h ⊆ A) :
    A \ helpers h ∪ helpers h = A :=
  sdiff_union_of_subset hA

omit [Fintype Y] [DecidableEq I] in
theorem projected_maximal_iff (h : I ↪ Y) (q : ANF Y) (A : Finset Y) :
    Maximal (project h q) A ↔ Disjoint A (helpers h) ∧ Maximal q (A ∪ helpers h) := by
  classical
  constructor
  · intro hmax
    have hA : Disjoint A (helpers h) := by
      by_contra h
      exact hmax.1 (by simp [project, h])
    refine ⟨hA, ⟨by simpa [project, hA] using hmax.1, ?_⟩⟩
    intro B hAB hB
    have hMB : helpers h ⊆ B := (subset_union_right : helpers h ⊆ A ∪ helpers h).trans hAB
    have hsd : Disjoint (B \ helpers h) (helpers h) := sdiff_disjoint
    have hsub : A ⊆ B \ helpers h := by
      intro a ha
      exact mem_sdiff.mpr ⟨hAB (mem_union_left _ ha), (disjoint_left.mp hA) ha⟩
    have hb' : project h q (B \ helpers h) ≠ 0 := by
      simpa [project, hsd, union_deletion hMB] using hB
    rw [← hmax.2 _ hsub hb', union_deletion hMB]
  · rintro ⟨hA, hmax⟩
    refine ⟨by simpa [project, hA] using hmax.1, ?_⟩
    intro B hAB hB
    have hBd : Disjoint B (helpers h) := by
      by_contra h
      exact hB (by simp [project, h])
    have hnot : q (B ∪ helpers h) ≠ 0 := by simpa [project, hBd] using hB
    have hU := hmax.2 _ (union_subset_union hAB Subset.rfl) hnot
    apply Subset.antisymm ?_ hAB
    intro b hb
    have hh : b ∈ A ∪ helpers h := by rw [← hU]; exact mem_union_left _ hb
    exact (mem_union.mp hh).resolve_right ((disjoint_left.mp hBd) hb)

omit [Fintype Y] [DecidableEq I] in
theorem projected_noCover_iff (h : I ↪ Y) (q : ANF Y) {A : Finset Y}
    (hA : Disjoint A (helpers h)) :
    NoCover (project h q) A ↔ NoCover q (A ∪ helpers h) := by
  constructor
  · intro hz B hB
    have hMB : helpers h ⊆ B := subset_union_right.trans hB
    have hsd : Disjoint (B \ helpers h) (helpers h) := sdiff_disjoint
    have hsub : A ⊆ B \ helpers h := fun _ ha =>
      mem_sdiff.mpr ⟨hB (mem_union_left _ ha), (disjoint_left.mp hA) ha⟩
    simpa [project, hsd, union_deletion hMB] using hz (B \ helpers h) hsub
  · intro hz B hB
    by_cases hBd : Disjoint B (helpers h)
    · simpa [project, hBd] using hz (B ∪ helpers h) (union_subset_union hB Subset.rfl)
    · simp [project, hBd]

omit [Fintype Y] [DecidableEq I] in
private theorem lift_size_disjoint {h : I ↪ Y} {A : Finset Y}
    (hs : Disjoint A (helpers h)) :
    (lift (I := I) (A ∪ helpers h)).card = 2 * Fintype.card I + A.card := by
  rw [lift, card_disjSum, card_union_of_disjoint hs]
  simp [helpers]
  omega

omit [Fintype Y] [DecidableEq Y] [DecidableEq I] in
private theorem lift_nonempty (hi : 0 < Fintype.card I) (A : Finset Y) :
    (lift (I := I) A).Nonempty := by
  let ⟨i⟩ := Fintype.card_pos_iff.mp hi
  exact ⟨Sum.inr i, by simp [lift]⟩

/-- Exact bounded-certificate transfer, including the guard alternative.
The source ANF can have the empty support as a maximal support. -/
theorem exact_decision_iff {h : I ↪ Y} {q : ANF Y} {d : Y}
    (hi : 2 ≤ Fintype.card I) (hd : Fresh h q d) (k : ℕ) :
    (∃ S, S.Nonempty ∧ Maximal (coeff h q) S ∧ S.card ≤ k) ↔
      Fintype.card (Y ⊕ I) - 1 ≤ k ∨
      ∃ A, Maximal (project h q) A ∧ 2 * Fintype.card I + A.card ≤ k := by
  have hip : 0 < Fintype.card I := by omega
  constructor
  · rintro ⟨S, _, hS, hbudget⟩
    rcases (maximal_support_iff hi hd S).mp hS with ⟨B, hB, hMB, rfl⟩ | hg
    · let A := B \ helpers h
      have hA : Disjoint A (helpers h) := sdiff_disjoint
      have hAB : A ∪ helpers h = B := union_deletion hMB
      have hmax := (projected_maximal_iff h q A).mpr ⟨hA, hAB ▸ hB⟩
      have hcount := lift_size_disjoint hA
      rw [hAB] at hcount
      exact Or.inr ⟨A, hmax, hcount ▸ hbudget⟩
    · exact Or.inl (guard_card hg ▸ hbudget)
  · rintro (hguard | ⟨A, hA, hbudget⟩)
    · let ⟨i⟩ := Fintype.card_pos_iff.mp hip
      have hg : Guard h (helperGuard h i) := Or.inl ⟨i, rfl⟩
      exact ⟨_, lift_nonempty hip _, (maximal_support_iff hi hd _).mpr (Or.inr hg),
        (guard_card hg).trans_le hguard⟩
    · obtain ⟨hdis, hmax⟩ := (projected_maximal_iff h q A).mp hA
      refine ⟨lift (A ∪ helpers h), lift_nonempty hip _, ?_,
        (lift_size_disjoint hdis).trans_le hbudget⟩
      exact (maximal_support_iff hi hd _).mpr
        (Or.inl ⟨_, hmax, subset_union_right, rfl⟩)

/-- In the budget range used by the reduction, only the projected source
certificates can witness a YES instance. -/
theorem exact_decision_below_guards {h : I ↪ Y} {q : ANF Y} {d : Y}
    (hi : 2 ≤ Fintype.card I) (hd : Fresh h q d) {k : ℕ}
    (hk : k < Fintype.card (Y ⊕ I) - 1) :
    (∃ S, S.Nonempty ∧ Maximal (coeff h q) S ∧ S.card ≤ k) ↔
      ∃ A, Maximal (project h q) A ∧ 2 * Fintype.card I + A.card ≤ k := by
  rw [exact_decision_iff hi hd]
  rw [or_iff_right (not_le_of_gt hk)]

/-- For uncovered sets, the same mandatory offset applies at every budget.
The dummy, if chosen, is part of the public set in this exact formula. -/
theorem zero_decision_iff {h : I ↪ Y} {q : ANF Y} {d : Y}
    (hi : 2 ≤ Fintype.card I) (hd : Fresh h q d) (k : ℕ) :
    (∃ S, S.Nonempty ∧ NoCover (coeff h q) S ∧ S.card ≤ k) ↔
      ∃ A, Disjoint A (helpers h) ∧ NoCover (project h q) A ∧
        2 * Fintype.card I + A.card ≤ k := by
  have hip : 0 < Fintype.card I := by omega
  constructor
  · rintro ⟨S, _, hz, hk⟩
    obtain ⟨hc, hn⟩ := (noCover_iff hi hd).mp hz
    have hh := disjSum_subset.mp hc
    let A := S.toLeft \ helpers h
    have hA : Disjoint A (helpers h) := sdiff_disjoint
    have ha : A ∪ helpers h = S.toLeft := union_deletion hh.1
    have hr : S.toRight = univ := Subset.antisymm (subset_univ _) hh.2
    have hs : S = lift (A ∪ helpers h) := eq_disjSum_iff.mpr ⟨ha.symm, hr⟩
    have hn' := (projected_noCover_iff h q hA).mpr (ha ▸ hn)
    rw [hs, lift_size_disjoint hA] at hk
    exact ⟨A, hA, hn', hk⟩
  · rintro ⟨A, hA, hn, hb⟩
    let S : Finset (Y ⊕ I) := lift (A ∪ helpers h)
    have hs : core h ⊆ S := by
      apply disjSum_subset.mpr
      simp [S, lift, subset_union_right]
    have hn' := (projected_noCover_iff h q hA).mp hn
    have hq : NoCover q S.toLeft := by simpa [S, lift] using hn'
    exact ⟨S, lift_nonempty hip _, (noCover_iff hi hd).mpr ⟨hs, hq⟩,
      (lift_size_disjoint hA).trans_le hb⟩

end Crown

