import CrownParity
import Address
import Mathlib.Data.Finset.Preimage

/-! Composition at the exact, pointwise parity-projection interface. -/

open Finset
open scoped BigOperators

namespace CrownCompose

open Crown

variable {X Y I : Type*}

/-- Restrict an assignment to embedded coordinates, then drop their labels. -/
noncomputable def pull (e : X ↪ Y) (U : Finset Y) : Finset X :=
  U.preimage e e.injective.injOn

@[simp] theorem mem_pull (e : X ↪ Y) (U : Finset Y) (x : X) :
    x ∈ pull e U ↔ e x ∈ U := mem_preimage

@[simp] theorem pull_map (e : X ↪ Y) (U : Finset X) : pull e (U.map e) = U :=
  preimage_map e U

private theorem map_pull_eq_of_subset [Fintype X] (e : X ↪ Y) {U : Finset Y}
    (hu : U ⊆ univ.map e) : (pull e U).map e = U := by
  ext y
  constructor
  · intro hy
    obtain ⟨x, hx, rfl⟩ := mem_map.mp hy
    exact (mem_pull e U x).mp hx
  · intro hy
    obtain ⟨x, _, rfl⟩ := mem_map.mp (hu hy)
    exact mem_map.mpr ⟨x, (mem_pull e U x).mpr hy, rfl⟩

private theorem map_subset_of_pull_subset (e : X ↪ Y) {A : Finset X} {U : Finset Y}
    (h : A ⊆ pull e U) : A.map e ⊆ U := by
  intro y hy
  obtain ⟨x, hx, rfl⟩ := mem_map.mp hy
  exact (mem_pull e U x).mp (h hx)

private theorem subset_pull_of_map_subset (e : X ↪ Y) {A : Finset X} {U : Finset Y}
    (h : A.map e ⊆ U) : A ⊆ pull e U :=
  fun x hx => (mem_pull e U x).mpr (h (mem_map_of_mem _ hx))

/-- Push coefficients to embedded supports. Outside coordinates are unused. -/
noncomputable def push [Fintype X] [DecidableEq Y] (e : X ↪ Y) (q : ANF X) : ANF Y :=
  fun A => if A ⊆ univ.map e then q (pull e A) else 0

theorem eval_push [Fintype X] [DecidableEq Y] (e : X ↪ Y) (q : ANF X) (U : Finset Y) :
    eval (push e q) U = eval q (pull e U) := by
  let E : Finset X ↪ Finset Y := ⟨fun A => A.map e, fun _ _ h => Finset.map_injective e h⟩
  have hsub : ((pull e U).powerset.map E) ⊆ U.powerset := by
    intro S hS
    obtain ⟨A, hA, rfl⟩ := mem_map.mp hS
    exact mem_powerset.mpr (map_subset_of_pull_subset e (mem_powerset.mp hA))
  unfold eval
  rw [← sum_subset hsub]
  · rw [sum_map]
    apply sum_congr rfl
    intro A _
    have himg : A.map e ⊆ (univ : Finset X).map e := map_subset_map.mpr (subset_univ _)
    change push e q (A.map e) = q A
    simp [push, himg]
  · intro S hS hnot
    apply if_neg
    intro himg
    have hSmap := map_pull_eq_of_subset e himg
    have hpsub : pull e S ⊆ pull e U := fun x hx =>
      (mem_pull e U x).mpr (mem_powerset.mp hS ((mem_pull e S x).mp hx))
    exact hnot (mem_map.mpr ⟨pull e S, mem_powerset.mpr hpsub, hSmap⟩)

theorem maximal_push_iff [Fintype X] [DecidableEq Y] (e : X ↪ Y)
    {q : ANF X} {S : Finset Y} :
    Maximal (push e q) S ↔ ∃ A, Maximal q A ∧ A.map e = S := by
  have coeff_on_map (A : Finset X) : push e q (A.map e) = q A := by
    simp [push, map_subset_map.mpr (subset_univ A)]
  constructor
  · intro hS
    have himg : S ⊆ (univ : Finset X).map e := by
      by_contra hn
      exact hS.1 (if_neg hn)
    let A := pull e S
    have hA : A.map e = S := map_pull_eq_of_subset e himg
    refine ⟨A, ⟨?_, ?_⟩, hA⟩
    · simpa [push, himg, A] using hS.1
    · intro B hAB hB
      have hsub : S ⊆ B.map e := hA ▸ (map_subset_map.mpr hAB)
      have he := hS.2 (B.map e) hsub (by rwa [coeff_on_map])
      exact (map_injective e) (he.trans hA.symm)
  · rintro ⟨A, hA, rfl⟩
    refine ⟨by simpa only [coeff_on_map] using hA.1, ?_⟩
    intro B hAB hB
    have himg : B ⊆ (univ : Finset X).map e := by
      by_contra hn
      exact hB (if_neg hn)
    have hh := hA.2 (pull e B) (subset_pull_of_map_subset e hAB)
      (by simpa [push, himg] using hB)
    rw [← hh, map_pull_eq_of_subset e himg]

theorem anf_eq_of_eval_eq [DecidableEq X] {q r : ANF X} (h : eval q = eval r) : q = r := by
  funext S
  calc
    q S = ClauseAddress.paritySum (eval q) S := (ClauseAddress.paritySum_involutive q S).symm
    _ = ClauseAddress.paritySum (eval r) S := by rw [h]
    _ = r S := ClauseAddress.paritySum_involutive r S

/-- Exact truth-table ANF, including the constant coefficient. -/
def anfOf [DecidableEq X] (f : Finset X → Bit) : ANF X :=
  ClauseAddress.paritySum f

@[simp] theorem eval_anfOf [DecidableEq X] (f : Finset X → Bit) : eval (anfOf f) = f :=
  funext (ClauseAddress.paritySum_involutive f)

def Nonconstant (f : Finset X → Bit) : Prop := ∃ U V, f U ≠ f V

theorem bounded_bcd_iff_maximal [DecidableEq X] (f : Finset X → Bit) (k : ℕ) :
    BoundedDerivative f 1 k ↔ ∃ A, A.Nonempty ∧ Maximal (anfOf f) A ∧ A.card ≤ k := by
  conv_lhs => rw [← eval_anfOf f]
  simp only [BoundedDerivative, constant_one_iff_maximal]

private theorem maximal_nonempty_of_nonconstant [DecidableEq X] {f : Finset X → Bit}
    (hn : Nonconstant f) {A : Finset X} (hA : Maximal (anfOf f) A) : A.Nonempty := by
  by_contra! hempty
  have h0 : A = ∅ := Finset.not_nonempty_iff_eq_empty.mp hempty
  have hconst := (constant_one_iff_maximal (anfOf f) ∅).mpr (h0 ▸ hA)
  obtain ⟨U, V, hUV⟩ := hn
  have h1 : ∀ W, f W = 1 := by
    intro W
    simpa [paritySum] using hconst W (by simp : Disjoint (∅ : Finset X) W)
  exact hUV ((h1 U).trans (h1 V).symm)

/-- Each endpoint is a genuine crown over an explicit positive 2CNF. -/
structure Stage (Y I : Type*) [Fintype Y] [Fintype I] [DecidableEq Y] where
  helper : I ↪ Y
  base : Finset (Y × Y)
  baseANF : ANF Y
  dummy : Y
  enough : 3 ≤ Fintype.card I
  odd : Odd (Fintype.card I)
  fresh : Fresh helper baseANF dummy
  distinct : DistinctEdges base
  realizes : ∀ U, eval baseANF U = truth base U

variable [Fintype Y] [Fintype I] [DecidableEq Y] [DecidableEq I]

def Stage.formula (c : Stage Y I) : Finset ((Y ⊕ I) × (Y ⊕ I)) :=
  edges c.helper c.base

noncomputable def Stage.output (c : Stage Y I) : Finset (Y ⊕ I) → Bit :=
  truth c.formula

def Stage.cost (_ : Stage Y I) : ℕ := 2 * Fintype.card I

def Stage.guardSize (_ : Stage Y I) : ℕ := Fintype.card (Y ⊕ I) - 1

/-- The source coordinates are embedded away from all helpers. For all
outside assignments, the truth parity of the old positive 2CNF equals the
source truth at its embedded coordinates. Any other outside bits are unused. -/
def Stage.Projects [Fintype X] (c : Stage Y I) (e : X ↪ Y) (f : Finset X → Bit) : Prop :=
  Disjoint (univ.map e) (helpers c.helper) ∧
  ∀ U, Disjoint (helpers c.helper) U →
    paritySum (truth c.base) (helpers c.helper) U = f (pull e U)

omit [Fintype Y] [DecidableEq I] in
private theorem eval_project_sdiff (h : I ↪ Y) (q : ANF Y) (U : Finset Y) :
    eval (project h q) U = eval (project h q) (U \ helpers h) := by
  symm
  unfold eval
  apply sum_subset (powerset_mono.mpr sdiff_subset)
  intro A hA hnot
  apply if_neg
  intro hd
  apply hnot
  exact mem_powerset.mpr fun y hy =>
    mem_sdiff.mpr ⟨mem_powerset.mp hA hy, (disjoint_left.mp hd) hy⟩

omit [DecidableEq I] in
theorem project_eval [Fintype X] (c : Stage Y I) (e : X ↪ Y) (f : Finset X → Bit)
    (hproj : c.Projects e f) : eval (project c.helper c.baseANF) = fun U => f (pull e U) := by
  funext U
  have hU : Disjoint (helpers c.helper) (U \ helpers c.helper) := disjoint_sdiff
  rw [eval_project_sdiff c.helper c.baseANF U, ← project_realizes_helper_derivative _ _ hU,
    funext c.realizes, hproj.2 _ hU]
  congr 1
  ext x
  have hn : e x ∉ helpers c.helper := (disjoint_left.mp hproj.1) (mem_map_of_mem _ (mem_univ _))
  simp [hn]

theorem stage_bcd_iff [Fintype X] [DecidableEq X] (c : Stage Y I) (e : X ↪ Y)
    (f : Finset X → Bit) (hproj : c.Projects e f) (hn : Nonconstant f)
    (k : ℕ) (hk : c.cost + k < c.guardSize) :
    BoundedDerivative c.output 1 (c.cost + k) ↔ BoundedDerivative f 1 k := by
  have hcoef : project c.helper c.baseANF = push e (anfOf f) := by
    apply anf_eq_of_eval_eq
    rw [project_eval c e f hproj]
    funext U
    rw [eval_push, eval_anfOf]
  have hbase := positive_crown_bcd_iff c.enough c.odd c.fresh c.distinct c.realizes hk
  change BoundedDerivative c.output 1 (c.cost + k) ↔ _ at hbase
  rw [hbase, bounded_bcd_iff_maximal, hcoef]
  constructor
  · rintro ⟨S, hS, hbudget⟩
    obtain ⟨A, hA, hAS⟩ := maximal_push_iff e |>.mp hS
    rw [← hAS, card_map] at hbudget
    change 2 * Fintype.card I + A.card ≤ 2 * Fintype.card I + k at hbudget
    exact ⟨A, maximal_nonempty_of_nonconstant hn hA, hA, by omega⟩
  · rintro ⟨A, _, hA, hkA⟩
    exact ⟨A.map e, (maximal_push_iff e).mpr ⟨A, hA, rfl⟩,
      by simpa only [card_map, Stage.cost] using Nat.add_le_add_left hkA (2 * Fintype.card I)⟩

theorem Stage.output_nonconstant (c : Stage Y I) : Nonconstant c.output := by
  have hip : 0 < Fintype.card I := by have := c.enough; omega
  obtain ⟨i⟩ := Fintype.card_pos_iff.mp hip
  obtain ⟨U, _, hU⟩ := positive_crown_essential c.enough c.odd c.distinct c.realizes (Sum.inr i)
  exact ⟨U, insert (Sum.inr i) U, hU⟩

/-- Composition of the two genuinely constructed positive crown endpoints.
The intermediate projection is nonconstant because the first crown has
essential marker variables. Both guard cutoffs are independent obligations. -/
theorem two_crowns_bcd_iff
    {Y₂ I₂ : Type*} [Fintype Y₂] [Fintype I₂] [DecidableEq Y₂] [DecidableEq I₂]
    [Fintype X] [DecidableEq X]
    (first : Stage Y I) (last : Stage Y₂ I₂)
    (e₁ : X ↪ Y) (e₂ : Y ⊕ I ↪ Y₂) (f : Finset X → Bit)
    (h₁ : first.Projects e₁ f) (h₂ : last.Projects e₂ first.output)
    (hn : Nonconstant f) (k : ℕ)
    (hk₁ : first.cost + k < first.guardSize)
    (hk₂ : last.cost + (first.cost + k) < last.guardSize) :
    BoundedDerivative last.output 1 (last.cost + (first.cost + k)) ↔ BoundedDerivative f 1 k :=
  (stage_bcd_iff last e₂ first.output h₂ first.output_nonconstant _ hk₂).trans
    (stage_bcd_iff first e₁ f h₁ hn k hk₁)

end CrownCompose

