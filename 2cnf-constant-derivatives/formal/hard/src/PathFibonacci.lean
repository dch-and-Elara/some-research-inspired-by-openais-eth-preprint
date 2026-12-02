import PathProtection
import Mathlib.Data.Nat.Fib.Basic

/-! Exact (natural-number, not parity) counts of the assignments of the
positive path used in Lemma 3, including a pin at an arbitrary vertex. -/

namespace CNFCompiler

open Finset Crown CrownCompose
open scoped BigOperators

/-- All Boolean assignments satisfying the actual positive-clause path. -/
noncomputable def pathModels (n : ℕ) : Finset (Fin n → Bool) := by
  classical
  exact univ.filter (fun a => Satisfies (pathEdges n) (trueSet a))

private def splitBool (n : ℕ) : (Bool × (Fin n → Bool)) ≃ (Fin (n+1) → Bool) where
  toFun t := Fin.cons t.1 t.2
  invFun a := (a 0, a ∘ Fin.succ)
  left_inv t := by ext i <;> simp
  right_inv a := by funext i; cases i using Fin.cases <;> simp [Function.comp_def]

/-- Count the actual accepting assignments of the existing path walk over ℕ. -/
private def walkCount (pins : List Bool) (prev : Bool) : ℕ :=
  ∑ a : Fin pins.length → Bool, if walk pins prev a = true then 1 else 0

private theorem walkCount_nil (b : Bool) : walkCount [] b = 1 := by
  haveI : Unique (Fin 0 → Bool) := ⟨⟨Fin.elim0⟩, fun _ => Subsingleton.elim _ _⟩
  simp [walkCount, walk]

private theorem walkCount_cons (p : Bool) (ps : List Bool) (prev : Bool) :
    walkCount (p :: ps) prev =
      (if prev then walkCount ps false else 0) + (if p then 0 else walkCount ps true) := by
  unfold walkCount
  change (∑ a : Fin (ps.length+1) → Bool, if walk (p :: ps) prev a = true then 1 else 0) = _
  rw [← (splitBool ps.length).sum_comp
      (fun a => if walk (p :: ps) prev a = true then (1 : ℕ) else 0)]
  rw [Fintype.sum_prod_type, Fintype.sum_bool]
  have h (x : Bool) (a : Fin ps.length → Bool) :
      walk (p :: ps) prev ((splitBool ps.length) (x,a)) =
        (((!p || !x) && (prev || x)) && walk ps x a) := by
    let v : Fin (ps.length+1) → Bool := Fin.cons x a
    have hv : v 0 = x := by simp [v]
    change (((!p || !v 0) && (prev || v 0)) && walk ps (v 0) (v ∘ Fin.succ)) = _
    have ht : v ∘ Fin.succ = a := by funext i; simp [v]
    rw [hv, ht]
  cases prev <;> cases p <;> simp [h, Nat.add_comm]

private theorem walkCount_unpinned (n : ℕ) :
    walkCount (List.replicate n false) false = Nat.fib (n+1) ∧
    walkCount (List.replicate n false) true = Nat.fib (n+2) := by
  induction n with
  | zero => simp [walkCount_nil]
  | succ n ih =>
    change walkCount (false :: List.replicate n false) false = Nat.fib (n+2) ∧
      walkCount (false :: List.replicate n false) true = Nat.fib ((n+1)+2)
    simp only [walkCount_cons, Bool.false_eq_true, ↓reduceIte, zero_add, ih.1, ih.2, true_and]
    exact Nat.fib_add_two.symm

private theorem walkCount_pinned (l r : ℕ) :
    walkCount (List.replicate l false ++ true :: List.replicate r false) false =
        Nat.fib l * Nat.fib (r+1) ∧
    walkCount (List.replicate l false ++ true :: List.replicate r false) true =
        Nat.fib (l+1) * Nat.fib (r+1) := by
  induction l with
  | zero => simp [walkCount_cons, (walkCount_unpinned r).1]
  | succ l ih =>
    change walkCount (false :: (List.replicate l false ++ true :: List.replicate r false)) false =
        Nat.fib (l+1) * Nat.fib (r+1) ∧
      walkCount (false :: (List.replicate l false ++ true :: List.replicate r false)) true =
        Nat.fib (l+2) * Nat.fib (r+1)
    simp [walkCount_cons, ih.1, ih.2, Nat.fib_add_two (n := l), Nat.add_mul]

private theorem actual_models (n : ℕ) (a : Fin n → Bool) :
    a ∈ pathModels n ↔
      ∀ i j : Fin n, i.val + 1 = j.val → a i = true ∨ a j = true := by
  classical
  simp only [pathModels, mem_filter, mem_univ, true_and, Satisfies, pathEdges, mem_trueSet]
  constructor
  · intro h i j
    exact h (i,j)
  · intro h p
    exact h p.1 p.2

private theorem walkCount_models (ps : List Bool) :
    ((pathModels ps.length).filter
      (fun a => ∀ i, ps.get i = true → a i = false)).card = walkCount ps true := by
  classical
  rw [walkCount, show (pathModels ps.length).filter (fun a => ∀ i, ps.get i = true → a i = false) =
      univ.filter (fun a => a ∈ pathModels ps.length ∧ (∀ i, ps.get i = true → a i = false)) by
    ext a; simp]
  rw [Finset.card_filter]
  apply sum_congr rfl
  intro a _
  have h : (a ∈ pathModels ps.length ∧ ∀ i, ps.get i = true → a i = false) ↔
      walk ps true a = true := by
    rw [actual_models, walk_iff]
    simp [and_comm]
  simp only [h]

/-- A path on n vertices has exactly F_(n+2) satisfying Boolean assignments. -/
theorem path_satisfying_count (n : ℕ) : (pathModels n).card = Nat.fib (n+2) := by
  let ps := List.replicate n false
  have h : (pathModels ps.length).card = Nat.fib (n+2) := by
    simpa [ps] using (walkCount_models ps).trans (walkCount_unpinned n).2
  exact (congrArg (fun k => (pathModels k).card) (List.length_replicate (a := false) (n := n))).symm.trans h

private theorem pin_get (l r : ℕ)
    (i : Fin (List.replicate l false ++ true :: List.replicate r false).length) :
    (List.replicate l false ++ true :: List.replicate r false).get i =
      decide (i.val = l) := by
  rw [List.get_eq_getElem]
  by_cases hi : i.val < l
  · rw [List.getElem_append_left (by simpa using hi), List.getElem_replicate]
    simp [Nat.ne_of_lt hi]
  · rw [List.getElem_append_right (by simp; omega)]
    simp only [List.length_replicate]
    by_cases hz : i.val = l
    · simp [hz]
    · have h : i.val - l = (i.val - (l+1))+1 := by omega
      simp [h,hz,List.getElem_cons_succ]

/-- At the zero-based vertex v the exact number of satisfying assignments with
v fixed to zero is F_(v+1) F_(n-v), including the two endpoints. -/
theorem path_pinned_satisfying_count (n : ℕ) (v : Fin n) :
    ((pathModels n).filter (fun a => a v = false)).card =
      Nat.fib (v.val+1) * Nat.fib (n-v.val) := by
  let l := v.val
  let r := n-1-v.val
  have hp : n = (List.replicate l false ++ true :: List.replicate r false).length := by
    simp [l, r]; omega
  have aux (N : ℕ) (w : Fin N) (hle : w.val = l)
      (hlen : N = (List.replicate l false ++ true :: List.replicate r false).length) :
      ((pathModels N).filter (fun a => a w = false)).card = Nat.fib (l+1) * Nat.fib (r+1) := by
    subst N
    have hfilter (a : Fin (List.replicate l false ++ true :: List.replicate r false).length → Bool) :
        (∀ i, (List.replicate l false ++ true :: List.replicate r false).get i = true →
            a i = false) ↔ a w = false := by
      simp only [pin_get, decide_eq_true_eq]
      exact ⟨fun h => h w hle, fun h i hi => (Fin.ext (hi.trans hle.symm)) ▸ h⟩
    simpa only [hfilter] using (walkCount_models _).trans (walkCount_pinned l r).2
  have hi : r+1 = n-v.val := by dsimp [r]; omega
  simpa only [l,hi] using aux n v rfl hp

end CNFCompiler
