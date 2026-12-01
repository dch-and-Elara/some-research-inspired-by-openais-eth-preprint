import RawReadTwoGraph
import CopyParity
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset

namespace WidthPaper.ReadTwo

open scoped BigOperators Classical
open CopyParity (Cube Bit project AgreesOutside)

variable {α : Type} [DecidableEq α] [Fintype α]

def bit (b : Bool) : Bit := if b then 1 else 0

theorem bit_injective : Function.Injective bit := by decide

@[simp] theorem bit_xor (a b : Bool) : bit (a ^^ b) = bit a + bit b := by
  cases a <;> cases b <;> decide

@[simp] theorem bit_and (a b : Bool) : bit (a && b) = bit a * bit b := by
  cases a <;> cases b <;> decide

def toBool (b : Bit) : Bool := b == 1

@[simp] theorem bit_toBool (b : Bit) : bit (toBool b) = b := by revert b; decide

@[simp] theorem toBool_bit (b : Bool) : toBool (bit b) = b := by revert b; decide

def substitute (S T : Finset α) (a : Cube α) : Cube α :=
  fun i => if i ∈ S then decide (i ∈ T) else a i

/-- Enumerate one Boolean fibre by the set of true values on its selected coordinates. -/
theorem project_eq_powerset (f : Cube α → Bit) (S : Finset α) (a : Cube α) :
    project f S a = ∑ T ∈ S.powerset, f (substitute S T a) := by
  rw [project, ← Finset.sum_filter]
  refine Finset.sum_bij (fun x _ => S.filter (fun i => x i = true)) ?_ ?_ ?_ ?_
  · intro x _
    exact Finset.mem_powerset.mpr (Finset.filter_subset _ _)
  · intro x hx y hy e
    have hx' := (Finset.mem_filter.mp hx).2
    have hy' := (Finset.mem_filter.mp hy).2
    funext i
    by_cases hi : i ∈ S
    · have he := congrArg (fun t : Finset α => i ∈ t) e
      simp only [Finset.mem_filter, hi, true_and, eq_iff_iff] at he
      exact Bool.eq_iff_iff.mpr he
    · exact (hx' i hi).trans (hy' i hi).symm
  · intro T hT
    have hsub := Finset.mem_powerset.mp hT
    refine ⟨substitute S T a, ?_, ?_⟩
    · simp +contextual [AgreesOutside, substitute]
    · ext i
      by_cases hi : i ∈ S
      · simp [substitute, hi]
      · have ht : i ∉ T := fun ht => hi (hsub ht)
        simp [hi, ht]
  · intro x hx
    have ha := (Finset.mem_filter.mp hx).2
    congr 1
    funext i
    by_cases hi : i ∈ S
    · cases he : x i <;> simp [substitute, hi, he]
    · simpa only [substitute, if_neg hi] using ha i hi

theorem project_insert (f : Cube α → Bit) (S : Finset α) (a : Cube α) {i : α}
    (hi : i ∉ S) :
    project f (insert i S) a =
      project f S (Function.update a i false) + project f S (Function.update a i true) := by
  simp only [project_eq_powerset]
  rw [Finset.sum_powerset_insert hi]
  congr 1 <;> apply Finset.sum_congr rfl <;> intro T hT <;> congr 1 <;> funext j
  all_goals
    have hsub := Finset.mem_powerset.mp hT
    by_cases hj : j = i
    · subst j
      have ht : i ∉ T := fun h => hi (hsub h)
      simp [substitute, hi, ht]
    · simp [substitute, hj]

def Independent (f : Cube α → Bit) (S : Finset α) : Prop :=
  ∀ a b, AgreesOutside S a b → f a = f b

omit [DecidableEq α] in
theorem project_mul (f g : Cube α → Bit) (S : Finset α) (a : Cube α)
    (hg : Independent g S) :
    project (fun x => f x * g x) S a = project f S a * g a := by
  unfold project
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro x _
  split_ifs with h
  · change f x * g x = f x * g a
    rw [hg x a h]
  · simp

theorem raw_derivative_project (x : Raw2CNF) (S : Finset (Fin x.n)) (a : Cube (Fin x.n)) :
    x.derivative S a = project (fun b => bit (x.eval b)) S a := by
  unfold Raw2CNF.derivative project
  congr 1
  · ext b
    simp
  · funext b
    by_cases h : ∀ i ∉ S, b i = a i <;> cases e : x.eval b <;>
      simp [bit, AgreesOutside, h, e]

#print axioms project_eq_powerset
#print axioms project_insert
#print axioms project_mul
#print axioms raw_derivative_project

end WidthPaper.ReadTwo

