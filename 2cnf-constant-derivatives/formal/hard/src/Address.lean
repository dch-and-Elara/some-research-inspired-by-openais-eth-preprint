import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.NormNum

/-! The finite semantics of the selector and clause-address construction in
Theorem E.4, equation (11), of arXiv:2611.00289. -/

namespace ClauseAddress

open Finset
open scoped BigOperators

abbrev Bit := ZMod 2
abbrev ANF (X : Type*) := Finset X → Bit

/-- A clause lists literal pairs (variable, value making the literal true).
An address is represented by the set of its one-valued bits. -/
abbrev AddressedClauses (I Y : Type*) := Finset Y → Finset (I × Bool)

variable {X I Y : Type*} [DecidableEq X] [DecidableEq I] [DecidableEq Y] [Fintype I]

/-- Evaluation of squarefree monomials is summation over subsets of the one-set.
Over ZMod 2 the same transform extracts the ANF coefficients from a truth table. -/
def paritySum (f : ANF X) (s : Finset X) : Bit :=
  ∑ t ∈ s.powerset, f t

private theorem bit_add_self (a : Bit) : a + a = 0 := by
  rw [← two_mul]
  have h : (2 : Bit) = 0 := by decide
  rw [h, zero_mul]

private theorem bit_one_of_ne_zero (a : Bit) (h : a ≠ 0) : a = 1 := by
  have ht : a = 0 ∨ a = 1 := by decide +revert
  exact ht.resolve_left h

theorem paritySum_involutive (f : ANF X) (s : Finset X) :
    paritySum (paritySum f) s = f s := by
  induction s using Finset.induction_on generalizing f with
  | empty => simp [paritySum]
  | @insert a s ha ih =>
    have hsplit (p : ANF X) (t : Finset X) (ht : a ∉ t) :
        paritySum p (insert a t) = paritySum p t + paritySum (fun u => p (insert a u)) t := by
      unfold paritySum
      exact sum_powerset_insert ht p
    have hpoint : ∀ t ∈ s.powerset, paritySum f (insert a t) =
        paritySum f t + paritySum (fun u => f (insert a u)) t := by
      intro t ht
      exact hsplit f t (fun hm => ha (mem_powerset.mp ht hm))
    calc
      paritySum (paritySum f) (insert a s)
          = paritySum (paritySum f) s +
              paritySum (fun t => paritySum f (insert a t)) s := hsplit _ _ ha
      _ = paritySum (paritySum f) s +
            (paritySum (paritySum f) s +
              paritySum (paritySum (fun u => f (insert a u))) s) := by
            congr 1
            unfold paritySum
            rw [← sum_add_distrib]
            exact sum_congr rfl hpoint
      _ = f (insert a s) := by simp only [ih, ← add_assoc, bit_add_self, zero_add]

def Maximal (f : ANF X) (s : Finset X) : Prop :=
  f s ≠ 0 ∧ ∀ t, s ⊆ t → f t ≠ 0 → t = s

private theorem paritySum_empty_indicator (s : Finset X) :
    paritySum (fun t => if t = ∅ then 1 else 0) s = 1 := by
  unfold paritySum
  rw [sum_eq_single_of_mem ∅ (mem_powerset.mpr (empty_subset _))]
  · simp
  · intro t _ ht
    simp [ht]

theorem maximal_empty_iff_all_one (f : ANF X) :
    Maximal (paritySum f) ∅ ↔ ∀ s, f s = 1 := by
  constructor
  · intro hf s
    have heq : paritySum f = fun t => if t = ∅ then 1 else 0 := by
      funext t
      by_cases ht : t = ∅
      · subst t
        exact bit_one_of_ne_zero _ hf.1
      · rw [if_neg ht]
        by_contra hn
        exact ht (hf.2 t (empty_subset _) hn)
    rw [← paritySum_involutive f s, heq, paritySum_empty_indicator]
  · intro hf
    have heq : paritySum f = fun t => if t = ∅ then 1 else 0 := by
      funext t
      have hfun : f = paritySum (fun s => if s = ∅ then 1 else 0) := by
        funext s
        rw [hf s, paritySum_empty_indicator]
      rw [hfun, paritySum_involutive]
    rw [heq]
    refine ⟨by simp, ?_⟩
    intro t _ ht
    by_contra hne
    exact ht (if_neg hne)

def g (clauses : AddressedClauses I Y) (i : I) (b : Bool) (y : Finset Y) : Bit :=
  if (i, b) ∈ clauses y then 0 else 1

def h (clauses : AddressedClauses I Y) (α : I → Bool) (y : Finset Y) : Bit :=
  1 + ∏ i, g clauses i (α i) y

omit [DecidableEq Y] in
theorem h_eq_one_iff (clauses : AddressedClauses I Y) (α : I → Bool) (y : Finset Y) :
    h clauses α y = 1 ↔ ∃ i, (i, α i) ∈ clauses y := by
  unfold h
  rw [add_eq_left]
  constructor
  · intro hp
    by_contra! hn
    have hone : (∏ i, g clauses i (α i) y) = 1 := by simp [g, hn]
    exact one_ne_zero (hone.symm.trans hp)
  · rintro ⟨i, hi⟩
    exact prod_eq_zero (mem_univ i) (if_pos hi)

/-- The selection monomial picks precisely one selector for each source variable.
The selectors labeled true and false are the paper's aᵢ and bᵢ. -/
def choice (α : I → Bool) : Finset (I × Bool) :=
  univ.map ⟨fun i => (i, α i), fun _ _ h => congrArg Prod.fst h⟩

omit [DecidableEq I] in
@[simp] theorem card_choice (α : I → Bool) : (choice α).card = Fintype.card I := by
  simp [choice]

omit [DecidableEq I] in
@[simp] theorem mem_choice (α : I → Bool) (i : I) (b : Bool) :
    (i, b) ∈ choice α ↔ α i = b := by
  simp [choice, Prod.ext_iff]

omit [DecidableEq I] in
theorem choice_injective : Function.Injective (choice (I := I)) := by
  intro α β hab
  funext i
  have hm : (i, α i) ∈ choice α := (mem_choice α i (α i)).mpr rfl
  rw [hab, mem_choice] at hm
  exact hm.symm

/-- The squarefree coefficient array obtained from parallel selector blocks and
the address ANF of each clause-testing truth table h clauses α. -/
def coeff (clauses : AddressedClauses I Y) (s : Finset ((I × Bool) ⊕ Y)) : Bit :=
  ∑ α : I → Bool,
    if s.toLeft = choice α then paritySum (h clauses α) s.toRight else 0

omit [DecidableEq Y] in
theorem coeff_choice (clauses : AddressedClauses I Y) (α : I → Bool) (J : Finset Y) :
    coeff clauses ((choice α).disjSum J) = paritySum (h clauses α) J := by
  unfold coeff
  rw [sum_eq_single_of_mem α (mem_univ α)]
  · simp
  · intro β _ hne
    rw [toLeft_disjSum, if_neg (fun he => hne (choice_injective he).symm)]

omit [DecidableEq Y] in
theorem supported_has_choice {clauses : AddressedClauses I Y}
    {s : Finset ((I × Bool) ⊕ Y)} (hs : coeff clauses s ≠ 0) :
    ∃ α, s.toLeft = choice α := by
  by_contra! hn
  exact hs (sum_eq_zero fun α _ => if_neg (hn α))

omit [DecidableEq Y] in
theorem maximal_choice_iff (clauses : AddressedClauses I Y) (α : I → Bool) (J : Finset Y) :
    Maximal (coeff clauses) ((choice α).disjSum J) ↔ Maximal (paritySum (h clauses α)) J := by
  constructor
  · intro hs
    refine ⟨by simpa only [coeff_choice] using hs.1, ?_⟩
    intro K hJK hK
    have hsub : (choice α).disjSum J ⊆ (choice α).disjSum K :=
      disjSum_subset.mpr (by
        rw [toLeft_disjSum, toRight_disjSum]
        exact ⟨Subset.rfl, hJK⟩)
    have heq := hs.2 _ hsub (by simpa only [coeff_choice] using hK)
    simpa using congrArg Finset.toRight heq
  · intro hJ
    refine ⟨by simpa only [coeff_choice] using hJ.1, ?_⟩
    intro s hsub hs
    obtain ⟨β, hβ⟩ := supported_has_choice hs
    have hparts := disjSum_subset.mp hsub
    have hchoice : choice α = choice β := by
      apply eq_of_subset_of_card_le
      · simpa only [hβ] using hparts.1
      · simp
    have hleft : s.toLeft = choice α := hβ.trans hchoice.symm
    have hsEq : s = (choice α).disjSum s.toRight := by
      rw [← hleft, toLeft_disjSum_toRight]
    have hright : s.toRight = J := by
      apply hJ.2 _ hparts.2
      have heval := congrArg (coeff clauses) hsEq
      rw [coeff_choice] at heval
      exact heval ▸ hs
    exact hsEq.trans (congrArg ((choice α).disjSum) hright)

/-- The actual pointwise Boolean circuit expression in equation (11).
The argument lists the selector bits and the address bits that are one. -/
def gadget (clauses : AddressedClauses I Y) (T : Finset ((I × Bool) ⊕ Y)) : Bit :=
  let x := fun i b => if (i, b) ∈ T.toLeft then (1 : Bit) else 0
  (∏ i, (x i true + x i false)) +
    ∏ i, (x i true * g clauses i true T.toRight + x i false * g clauses i false T.toRight)

omit [DecidableEq I] [DecidableEq Y] [Fintype I] in
private theorem sum_split (T : Finset ((I × Bool) ⊕ Y))
    (p : Finset (I × Bool) → Finset Y → Bit) :
    (∑ S ∈ T.powerset, p S.toLeft S.toRight) =
      ∑ A ∈ T.toLeft.powerset, ∑ J ∈ T.toRight.powerset, p A J := by
  rw [← sum_product' T.toLeft.powerset T.toRight.powerset p]
  apply sum_bij (fun s _ => (s.toLeft, s.toRight))
  · intro s hs
    have hs' := mem_powerset.mp hs
    rw [← toLeft_disjSum_toRight (u := s), disjSum_subset] at hs'
    exact mem_product.mpr ⟨mem_powerset.mpr hs'.1, mem_powerset.mpr hs'.2⟩
  · intro s _ t _ he
    have hl : s.toLeft = t.toLeft := congrArg Prod.fst he
    have hr : s.toRight = t.toRight := congrArg Prod.snd he
    calc
      s = s.toLeft.disjSum s.toRight := toLeft_disjSum_toRight.symm
      _ = t.toLeft.disjSum t.toRight := by rw [hl, hr]
      _ = t := toLeft_disjSum_toRight
  · rintro ⟨A,J⟩ h
    obtain ⟨hA, hJ⟩ := mem_product.mp h
    exact ⟨A.disjSum J,
      mem_powerset.mpr (disjSum_subset.mpr ⟨mem_powerset.mp hA, mem_powerset.mp hJ⟩),
      by simp⟩
  · intros
    rfl

private theorem sum_pair_products (f : I → Bool → Bit) :
    (∑ α : I → Bool, ∏ i, f i (α i)) = ∏ i, (f i true + f i false) := by
  rw [← Fintype.prod_sum]
  simp [add_comm]

theorem eval_coeff (clauses : AddressedClauses I Y) (T : Finset ((I × Bool) ⊕ Y)) :
    paritySum (coeff clauses) T = gadget clauses T := by
  let x := fun (i : I) (b : Bool) => if (i,b) ∈ T.toLeft then (1 : Bit) else 0
  have hexpand : gadget clauses T = ∑ α : I → Bool, (∏ i, x i (α i)) * h clauses α T.toRight := by
    change (∏ i, (x i true + x i false)) +
        (∏ i, (x i true * g clauses i true T.toRight + x i false * g clauses i false T.toRight)) = _
    simp only [h, mul_add, mul_one, ← Finset.prod_mul_distrib, sum_add_distrib]
    rw [sum_pair_products x, sum_pair_products (fun i b => x i b * g clauses i b T.toRight)]
  rw [hexpand]
  unfold paritySum coeff
  rw [sum_comm]
  apply sum_congr rfl
  intro α _
  rw [sum_split T (fun A J => if A = choice α then paritySum (h clauses α) J else 0)]
  have hproduct : (∏ i, x i (α i)) = if choice α ⊆ T.toLeft then 1 else 0 := by
    unfold x
    rw [Fintype.prod_ite_zero]
    simp only [prod_const_one]
    congr 1
    apply propext
    constructor
    · intro hAll z hz
      obtain ⟨i,b⟩ := z
      rw [mem_choice] at hz
      simpa only [hz] using hAll i
    · intro hSub i
      exact hSub ((mem_choice α i (α i)).mpr rfl)
  rw [hproduct]
  by_cases hsub : choice α ⊆ T.toLeft
  · rw [if_pos hsub, one_mul, sum_eq_single_of_mem (choice α) (mem_powerset.mpr hsub)]
    · simpa [paritySum] using paritySum_involutive (h clauses α) T.toRight
    · intro A _ hne
      simp [hne]
  · rw [if_neg hsub, zero_mul]
    apply sum_eq_zero
    intro A hA
    have hne : A ≠ choice α := fun he => hsub (he ▸ mem_powerset.mp hA)
    simp [hne]

theorem coeff_eq_anf (clauses : AddressedClauses I Y) :
    coeff clauses = paritySum (gadget clauses) := by
  funext T
  have heq : gadget clauses = paritySum (coeff clauses) :=
    funext fun S => (eval_coeff clauses S).symm
  rw [heq, paritySum_involutive]

/-- A nonempty maximal ANF support of degree at most the source variable count
exists exactly when one source assignment satisfies the clause at every address. -/
theorem exists_small_maximal_iff (clauses : AddressedClauses I Y)
    (hn : 0 < Fintype.card I) :
    (∃ S : Finset ((I × Bool) ⊕ Y), S.Nonempty ∧ S.card ≤ Fintype.card I ∧
        Maximal (paritySum (gadget clauses)) S) ↔
      ∃ α : I → Bool, ∀ y : Finset Y, ∃ i, (i, α i) ∈ clauses y := by
  rw [← coeff_eq_anf]
  constructor
  · rintro ⟨S, _, hcard, hS⟩
    obtain ⟨α, hα⟩ := supported_has_choice hS.1
    have hS_eq : S = (choice α).disjSum S.toRight := by
      rw [← hα, toLeft_disjSum_toRight]
    rw [hS_eq, card_disjSum, card_choice] at hcard
    have hzero : S.toRight.card = 0 := by omega
    have hright : S.toRight = ∅ := card_eq_zero.mp hzero
    have hempty : Maximal (paritySum (h clauses α)) ∅ := by
      rw [hS_eq, hright, maximal_choice_iff] at hS
      exact hS
    exact ⟨α, fun y => (h_eq_one_iff clauses α y).mp
      ((maximal_empty_iff_all_one (h clauses α)).mp hempty y)⟩
  · rintro ⟨α, hα⟩
    have hconst (y : Finset Y) : h clauses α y = 1 := (h_eq_one_iff clauses α y).mpr (hα y)
    have hcard : ((choice α).disjSum (∅ : Finset Y)).card = Fintype.card I := by simp
    exact ⟨(choice α).disjSum ∅, Finset.card_pos.mp (hcard.symm ▸ hn), hcard.le,
      (maximal_choice_iff clauses α ∅).mpr ((maximal_empty_iff_all_one _).mpr hconst)⟩

/-- A surjective address decoder may repeat clauses while preserving the SAT question. -/
theorem exists_small_maximal_iff_indexed {J : Type*} (clauses : J → Finset (I × Bool))
    (index : Finset Y → J) (hindex : Function.Surjective index) (hn : 0 < Fintype.card I) :
    (∃ S : Finset ((I × Bool) ⊕ Y), S.Nonempty ∧ S.card ≤ Fintype.card I ∧
        Maximal (paritySum (gadget (clauses ∘ index))) S) ↔
      ∃ α : I → Bool, ∀ j : J, ∃ i, (i, α i) ∈ clauses j := by
  rw [exists_small_maximal_iff (clauses ∘ index) hn]
  constructor
  · rintro ⟨α, hα⟩
    refine ⟨α, ?_⟩
    intro j
    obtain ⟨y, rfl⟩ := hindex j
    exact hα y
  · rintro ⟨α, hα⟩
    exact ⟨α, fun y => hα (index y)⟩

end ClauseAddress
