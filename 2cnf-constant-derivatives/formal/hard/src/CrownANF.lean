import Mathlib.Data.Finset.Sum
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.NormNum

/-! The support-level crown of §5.2 / Appendix A.2 of arXiv:2611.00289.
Old coordinates and marker coordinates are disjoint by construction. -/

open Finset
open scoped BigOperators

namespace Crown

abbrev Bit := ZMod 2
abbrev ANF (α : Type*) := Finset α → Bit

variable {Y I : Type*} [Fintype Y] [Fintype I] [DecidableEq Y] [DecidableEq I]

/-- A Kronecker delta for a squarefree monomial. -/
def delta {α : Type*} [DecidableEq α] (A S : Finset α) : Bit := if S = A then 1 else 0

def helpers (h : I ↪ Y) : Finset Y := univ.map h

def core (h : I ↪ Y) : Finset (Y ⊕ I) := (helpers h).disjSum univ

def lift (A : Finset Y) : Finset (Y ⊕ I) := A.disjSum univ

def helperGuard (h : I ↪ Y) (i : I) : Finset (Y ⊕ I) := lift (univ.erase (h i))

def markerGuard (Y : Type*) [Fintype Y] [DecidableEq Y] (i : I) : Finset (Y ⊕ I) :=
  univ.disjSum (univ.erase i)

def Guard (h : I ↪ Y) (S : Finset (Y ⊕ I)) : Prop :=
  (∃ i, S = helperGuard h i) ∨ (∃ i, S = markerGuard Y i)

/-- Equation (9), with the full monomial canceled. A and B index old and marker
parts of the coefficient. Truth realization for odd |I| is proved separately. -/
def splitCoeff (h : I ↪ Y) (q : ANF Y) (A : Finset Y) (B : Finset I) : Bit :=
  (q A + ∑ i : I, delta (univ.erase (h i)) A) * delta univ B +
  delta univ A * delta ∅ B +
  ∑ i : I, (delta (univ.erase (h i)) A + delta univ A) * delta (univ.erase i) B

def coeff (h : I ↪ Y) (q : ANF Y) : ANF (Y ⊕ I) :=
  fun S => splitCoeff h q S.toLeft S.toRight

def Maximal {α : Type*} (q : ANF α) (A : Finset α) : Prop :=
  q A ≠ 0 ∧ ∀ B, A ⊆ B → q B ≠ 0 → B = A

def NoCover {α : Type*} (q : ANF α) (A : Finset α) : Prop :=
  ∀ B, A ⊆ B → q B = 0

/-- The dummy belongs to the old universe, to none of the helper slots, and to
no nonzero old coefficient. -/
def Fresh (h : I ↪ Y) (q : ANF Y) (d : Y) : Prop :=
  d ∉ helpers h ∧ ∀ A, d ∈ A → q A = 0

omit [Fintype Y] [DecidableEq Y] [DecidableEq I] in
@[simp] theorem mem_helpers (h : I ↪ Y) (i : I) : h i ∈ helpers h :=
  mem_map.mpr ⟨i, mem_univ _, rfl⟩

@[simp] theorem helperGuard_eq_erase (h : I ↪ Y) (i : I) :
    helperGuard h i = univ.erase (Sum.inl (h i)) := by
  ext z
  cases z <;> simp [helperGuard, lift]

@[simp] theorem markerGuard_eq_erase (i : I) :
    markerGuard Y i = univ.erase (Sum.inr i) := by
  ext z
  cases z <;> simp [markerGuard]

theorem guard_card {h : I ↪ Y} {S : Finset (Y ⊕ I)} (hS : Guard h S) :
    S.card = Fintype.card (Y ⊕ I) - 1 := by
  rcases hS with ⟨i, rfl⟩ | ⟨i, rfl⟩ <;> simp [card_erase_of_mem]

private theorem erase_univ_injective {α : Type*} [Fintype α] [DecidableEq α] :
    Function.Injective (fun a : α => univ.erase a) := by
  intro a b hab
  by_contra hne
  have h : a ∈ (univ : Finset α).erase b := mem_erase.mpr ⟨hne, mem_univ _⟩
  change univ.erase a = univ.erase b at hab
  rw [← hab] at h
  exact (mem_erase.mp h).1 rfl

omit [DecidableEq I] in
private theorem univ_ne_empty_of_pos (hi : 0 < Fintype.card I) :
    (univ : Finset I) ≠ ∅ := by
  intro he
  have hh := congrArg Finset.card he
  simp at hh
  omega

theorem splitCoeff_full_markers (h : I ↪ Y) (q : ANF Y) (A : Finset Y)
    (hi : 0 < Fintype.card I) :
    splitCoeff h q A univ = q A + ∑ i : I, delta (univ.erase (h i)) A := by
  have herase (i : I) : (univ : Finset I) ≠ univ.erase i :=
    fun hh => (mem_erase.mp ((Finset.ext_iff.mp hh i).mp (mem_univ _))).1 rfl
  simp [splitCoeff, delta, univ_ne_empty_of_pos hi, herase]

/-- On all supports containing all helpers and all markers, the crown leaves
exactly the old coefficient. -/
theorem coeff_of_core_subset {h : I ↪ Y} {q : ANF Y} {S : Finset (Y ⊕ I)}
    (hi : 0 < Fintype.card I) (hs : core h ⊆ S) :
    coeff h q S = q S.toLeft := by
  have hh := disjSum_subset.mp hs
  have hright : S.toRight = univ := Subset.antisymm (subset_univ _) hh.2
  change splitCoeff h q S.toLeft S.toRight = q S.toLeft
  rw [hright, splitCoeff_full_markers h q _ hi]
  suffices hz : (∑ i : I, delta (univ.erase (h i)) S.toLeft) = 0 by simp [hz]
  apply sum_eq_zero
  intro i _
  apply if_neg
  intro he
  have hm := hh.1 (mem_helpers h i)
  rw [he] at hm
  exact (mem_erase.mp hm).1 rfl

theorem full_absent {h : I ↪ Y} {q : ANF Y} {d : Y}
    (hi : 0 < Fintype.card I) (hd : Fresh h q d) :
    coeff h q (univ : Finset (Y ⊕ I)) = 0 := by
  rw [coeff_of_core_subset hi (subset_univ _)]
  exact hd.2 _ (mem_toLeft.mpr (mem_univ _))

theorem helperGuard_supported {h : I ↪ Y} {q : ANF Y} {d : Y}
    (hi : 0 < Fintype.card I) (hd : Fresh h q d) (i : I) :
    coeff h q (helperGuard h i) = 1 := by
  change splitCoeff h q (lift (univ.erase (h i))).toLeft
    (lift (univ.erase (h i))).toRight = 1
  simp only [lift, toLeft_disjSum, toRight_disjSum]
  rw [splitCoeff_full_markers h q _ hi]
  have hne : d ≠ h i := fun he => hd.1 (he ▸ mem_helpers h i)
  rw [hd.2 _ (mem_erase.mpr ⟨hne, mem_univ _⟩), zero_add,
    sum_eq_single_of_mem i (mem_univ _)]
  · simp [delta]
  · intro j _ hji
    exact if_neg (fun he => hji (h.injective (erase_univ_injective he.symm)))

theorem markerGuard_supported (h : I ↪ Y) (q : ANF Y) (hi : 2 ≤ Fintype.card I) (i : I) :
    coeff h q (markerGuard Y i) = 1 := by
  have hne : (univ : Finset I).erase i ≠ ∅ := by
    intro he
    have hc := congrArg Finset.card he
    simp [card_erase_of_mem, mem_univ] at hc
    omega
  have hfull : (univ : Finset I).erase i ≠ univ := by
    intro he
    have hm := (Finset.ext_iff.mp he i).mpr (mem_univ _)
    exact (mem_erase.mp hm).1 rfl
  have hy (j : I) : (univ : Finset Y) ≠ univ.erase (h j) := by
    intro he
    have hm := (Finset.ext_iff.mp he (h j)).mp (mem_univ _)
    exact (mem_erase.mp hm).1 rfl
  change splitCoeff h q ((univ : Finset Y).disjSum (univ.erase i)).toLeft
    ((univ : Finset Y).disjSum (univ.erase i)).toRight = 1
  have hiff (j : I) : (univ : Finset I).erase i = univ.erase j ↔ i = j :=
    erase_univ_injective.eq_iff
  simp [splitCoeff, delta, hne, hfull, hy, hiff]

private theorem noncore_subset_guard {h : I ↪ Y} {S : Finset (Y ⊕ I)}
    (hs : ¬ core h ⊆ S) : ∃ G, Guard h G ∧ S ⊆ G := by
  classical
  by_contra! hn
  apply hs
  intro z hz
  by_contra hnot
  cases z with
  | inl a =>
    have ha : a ∈ helpers h := by simpa [core] using hz
    obtain ⟨i, _, hi⟩ := mem_map.mp ha
    have hsub : S ⊆ helperGuard h i := by
      rw [helperGuard_eq_erase]
      intro v hv
      refine mem_erase.mpr ⟨?_, mem_univ _⟩
      rintro rfl
      exact hnot (hi ▸ hv)
    exact hn _ (Or.inl ⟨i, rfl⟩) hsub
  | inr i =>
    have hsub : S ⊆ markerGuard Y i := by
      rw [markerGuard_eq_erase]
      intro v hv
      exact mem_erase.mpr ⟨fun he => hnot (he ▸ hv), mem_univ _⟩
    exact hn _ (Or.inr ⟨i, rfl⟩) hsub

private theorem guard_supported {h : I ↪ Y} {q : ANF Y} {d : Y}
    (hi : 2 ≤ Fintype.card I) (hd : Fresh h q d) {S : Finset (Y ⊕ I)}
    (hs : Guard h S) : coeff h q S ≠ 0 := by
  rcases hs with ⟨i, rfl⟩ | ⟨i, rfl⟩
  · rw [helperGuard_supported (by omega) hd]
    exact one_ne_zero
  · rw [markerGuard_supported h q hi]
    exact one_ne_zero

private theorem erase_maximal_of_full_absent {α : Type*} [Fintype α] [DecidableEq α]
    (q : ANF α) (hfull : q univ = 0) (a : α) (ha : q (univ.erase a) ≠ 0) :
    Maximal q (univ.erase a) := by
  refine ⟨ha, fun S hs hS => ?_⟩
  by_cases hmem : a ∈ S
  · have hU : S = univ := by
      apply eq_univ_of_forall
      intro b
      by_cases he : b = a
      · exact he ▸ hmem
      · exact hs (mem_erase.mpr ⟨he, mem_univ _⟩)
    exact False.elim (hS (hU ▸ hfull))
  · exact Subset.antisymm (fun b hb => mem_erase.mpr ⟨fun he => hmem (he ▸ hb), mem_univ _⟩) hs

/-- The exact three-family list of maximal supports. The algebraic formula uses
only |I| ≥ 2 here. Realizing it as a crown truth table additionally uses odd |I|. -/
theorem maximal_support_iff {h : I ↪ Y} {q : ANF Y} {d : Y}
    (hi : 2 ≤ Fintype.card I) (hd : Fresh h q d) (S : Finset (Y ⊕ I)) :
    Maximal (coeff h q) S ↔
      (∃ A, Maximal q A ∧ helpers h ⊆ A ∧ S = lift A) ∨ Guard h S := by
  have hip : 0 < Fintype.card I := by omega
  constructor
  · intro hs
    by_cases hc : core h ⊆ S
    · have hh := disjSum_subset.mp hc
      have hr : S.toRight = univ := Subset.antisymm (subset_univ _) hh.2
      have hl : S = lift S.toLeft := eq_disjSum_iff.mpr ⟨rfl, hr⟩
      refine Or.inl ⟨S.toLeft, ⟨?_, ?_⟩, hh.1, hl⟩
      · simpa only [coeff_of_core_subset hip hc] using hs.1
      · intro B hB hb
        have hSB : S ⊆ lift B := subset_disjSum.mpr ⟨hB, subset_univ _⟩
        have hCB := hc.trans hSB
        have hbs : coeff h q (lift B) ≠ 0 := by
          rw [coeff_of_core_subset hip hCB]
          simpa [lift] using hb
        simpa [lift] using congrArg Finset.toLeft (hs.2 (lift B) hSB hbs)
    · obtain ⟨G, hg, hsub⟩ := noncore_subset_guard hc
      exact Or.inr ((hs.2 G hsub (guard_supported hi hd hg)) ▸ hg)
  · rintro (⟨A, hA, hh, rfl⟩ | hg)
    · have hC : core h ⊆ lift A := by
        apply disjSum_subset.mpr
        simp [lift, hh]
      refine ⟨?_, ?_⟩
      · rw [coeff_of_core_subset hip hC]
        simpa [lift] using hA.1
      · intro B hB hb
        have hCB := hC.trans hB
        have hrs := disjSum_subset.mp hB
        rw [coeff_of_core_subset hip hCB] at hb
        exact eq_disjSum_iff.mpr ⟨hA.2 _ hrs.1 hb, Subset.antisymm (subset_univ _) hrs.2⟩
    · have hS := guard_supported hi hd hg
      have hfull := full_absent hip hd
      rcases hg with ⟨i, rfl⟩ | ⟨i, rfl⟩
      · simpa [helperGuard_eq_erase] using
          erase_maximal_of_full_absent (coeff h q) hfull (Sum.inl (h i))
            (by simpa [helperGuard_eq_erase] using hS)
      · simpa [markerGuard_eq_erase] using
          erase_maximal_of_full_absent (coeff h q) hfull (Sum.inr i)
            (by simpa [markerGuard_eq_erase] using hS)

/-- Guards force every zero cube to use both the helpers and the markers. -/
theorem noCover_iff {h : I ↪ Y} {q : ANF Y} {d : Y} {S : Finset (Y ⊕ I)}
    (hi : 2 ≤ Fintype.card I) (hd : Fresh h q d) :
    NoCover (coeff h q) S ↔ core h ⊆ S ∧ NoCover q S.toLeft := by
  have hip : 0 < Fintype.card I := by omega
  constructor
  · intro hz
    have hc : core h ⊆ S := by
      by_contra hn
      obtain ⟨G, hg, hs⟩ := noncore_subset_guard hn
      exact guard_supported hi hd hg (hz G hs)
    refine ⟨hc, fun B hB => ?_⟩
    have hsub : S ⊆ lift B := subset_disjSum.mpr ⟨hB, subset_univ _⟩
    have hh := hz (lift B) hsub
    rw [coeff_of_core_subset hip (hc.trans hsub)] at hh
    simpa [lift] using hh
  · rintro ⟨hc, hz⟩ B hB
    rw [coeff_of_core_subset hip (hc.trans hB)]
    exact hz _ (toLeft_subset_toLeft hB)

end Crown

