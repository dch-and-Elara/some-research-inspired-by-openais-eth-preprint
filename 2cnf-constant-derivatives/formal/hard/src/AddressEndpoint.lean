import ActualGadget

/-! Optional final connection to the address-selector truth function of E.4. -/

open Finset
open scoped BigOperators

namespace CrownCompose

open Crown

variable {J A L : Type*} [Fintype J] [DecidableEq J] [DecidableEq A]

theorem addressed_bcd_iff (clauses : L → Finset (J × Bool)) (index : Finset A → L)
    (hindex : Function.Surjective index) (hn : 0 < Fintype.card J) :
    BoundedDerivative (ClauseAddress.gadget (clauses ∘ index)) 1 (Fintype.card J) ↔
      ∃ a : J → Bool, ∀ l : L, ∃ j, (j, a j) ∈ clauses l := by
  rw [bounded_bcd_iff_maximal]
  refine Iff.trans ?_ (ClauseAddress.exists_small_maximal_iff_indexed clauses index hindex hn)
  constructor
  · rintro ⟨S, hS, hmax, hk⟩
    exact ⟨S, hS, hk, hmax⟩
  · rintro ⟨S, hS, hk, hmax⟩
    exact ⟨S, hS, hmax, hk⟩

omit [DecidableEq A] in
private theorem selected_assignment_value (clauses : ClauseAddress.AddressedClauses J A)
    (a : J → Bool) (y : Finset A) :
    ClauseAddress.gadget clauses ((ClauseAddress.choice a).disjSum y) =
      ClauseAddress.h clauses a y := by
  have h1 (j : J) : ((if a j = true then 1 else 0) : Bit) +
      (if a j = false then 1 else 0) = 1 := by
    cases a j <;> decide
  have h2 (j : J) :
      (if a j = true then 1 else 0) * ClauseAddress.g clauses j true y +
      (if a j = false then 1 else 0) * ClauseAddress.g clauses j false y =
        ClauseAddress.g clauses j (a j) y := by
    cases ha : a j <;> simp
  simp only [ClauseAddress.gadget, toLeft_disjSum, toRight_disjSum,
    ClauseAddress.mem_choice, h1, h2, prod_const_one, ClauseAddress.h]

omit [DecidableEq A] in
/-- One nonempty addressed clause and a nonempty selector index suffice.
The empty input has value zero and the selected assignment has value one. -/
theorem addressed_nonconstant (clauses : ClauseAddress.AddressedClauses J A)
    (hn : 0 < Fintype.card J) (hclause : ∃ y, (clauses y).Nonempty) :
    Nonconstant (ClauseAddress.gadget clauses) := by
  obtain ⟨j⟩ := Fintype.card_pos_iff.mp hn
  obtain ⟨y, ⟨⟨i,b⟩,hi⟩⟩ := hclause
  let a : J → Bool := fun _ => b
  have hzero : ClauseAddress.gadget clauses ∅ = 0 := by
    have hp : (∏ _ : J, (0 : Bit)) = 0 := prod_eq_zero (mem_univ j) rfl
    have hempty : (∅ : Finset ((J × Bool) ⊕ A)).toLeft = ∅ := by
      ext p
      simp
    simp [ClauseAddress.gadget, hempty, hp]
  have hone : ClauseAddress.gadget clauses ((ClauseAddress.choice a).disjSum y) = 1 := by
    rw [selected_assignment_value]
    exact (ClauseAddress.h_eq_one_iff clauses a y).mpr ⟨i, hi⟩
  exact ⟨∅, (ClauseAddress.choice a).disjSum y, by rw [hzero, hone]; exact zero_ne_one⟩

/-- From the E.4 source formula through the concrete compressed crown to the
actual final positive 2CNF. The first compiler is used only by its pointwise
parity contract. -/
theorem addressed_actual_two_crowns_iff
    {m : ℕ} {β : Type*} [Fintype β] [DecidableEq β] [Fintype A]
    (clauses : L → Finset (J × Bool)) (index : Finset A → L)
    (hindex : Function.Surjective index) (hn : 0 < Fintype.card J)
    (hclause : ∃ l, (clauses l).Nonempty)
    (first : Stage (InnerOld m β) (Fin m)) (hfirst : first.helper = innerHelper)
    (e : ((J × Bool) ⊕ A) ↪ InnerOld m β)
    (hproj : first.Projects e (ClauseAddress.gadget (clauses ∘ index)))
    (hk : first.cost + Fintype.card J < first.guardSize) :
    BoundedDerivative (outerStage first.base first.distinct).output 1
      ((outerStage first.base first.distinct).cost + (first.cost + Fintype.card J)) ↔
      ∃ a : J → Bool, ∀ l : L, ∃ j, (j, a j) ∈ clauses l := by
  have hg : ∃ y, ((clauses ∘ index) y).Nonempty := by
    obtain ⟨l,hl⟩ := hclause
    obtain ⟨y,rfl⟩ := hindex l
    exact ⟨y,hl⟩
  exact (actual_two_crowns_bcd_iff first hfirst e _ hproj
    (addressed_nonconstant _ hn hg) _ hk).trans (addressed_bcd_iff clauses index hindex hn)

end CrownCompose

