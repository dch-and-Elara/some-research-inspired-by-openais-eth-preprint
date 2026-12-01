import AddressClauseSpec

set_option autoImplicit false

namespace WidthPaper.ReductionComplete.Normalize

theorem rankedValue_injective : Function.Injective rankedValue := by
  intro a b h
  rcases a with ⟨p,x⟩
  rcases b with ⟨q,y⟩
  cases p <;> cases q <;>
    simp only [rankedValue,signedOrdinal,Bool.false_eq_true,if_false,if_true] at h
  · have e : x = y := by omega
    rw [e]
  · omega
  · omega
  · have e : x = y := by omega
    rw [e]

theorem mem_insertRanked (x y : RankedLiteral) (xs : List RankedLiteral) :
    y ∈ insertStrict rankedLT x xs ↔ y = x ∨ y ∈ xs := by
  induction xs with
  | nil => simp [insertStrict]
  | cons a as ih =>
    by_cases p : rankedValue a < rankedValue x
    · simp only [insertStrict,rankedLT,decide_eq_true p,if_true,List.mem_cons,ih]
      tauto
    · by_cases q : rankedValue x < rankedValue a
      · simp [insertStrict,rankedLT,p,q]
      · have e : a = x := rankedValue_injective (by omega)
        subst a
        simp [insertStrict,rankedLT]

theorem insertRanked_sorted (x : RankedLiteral) (xs : List RankedLiteral)
    (h : xs.Pairwise (fun a b => rankedValue a < rankedValue b)) :
    (insertStrict rankedLT x xs).Pairwise (fun a b => rankedValue a < rankedValue b) := by
  induction xs with
  | nil => simp [insertStrict]
  | cons a as ih =>
    obtain ⟨before,rest⟩ := List.pairwise_cons.mp h
    by_cases p : rankedValue a < rankedValue x
    · simp only [insertStrict,rankedLT,decide_eq_true p,if_true,List.pairwise_cons]
      refine ⟨?_,ih rest⟩
      intro y hy
      rcases (mem_insertRanked x y as).mp hy with rfl | known
      · exact p
      · exact before _ known
    · by_cases q : rankedValue x < rankedValue a
      · have e : insertStrict rankedLT x (a::as) = x::a::as := by simp [insertStrict,rankedLT,p,q]
        rw [e,List.pairwise_cons,List.pairwise_cons]
        refine ⟨?_,before,rest⟩
        intro y hy
        rcases List.mem_cons.mp hy with rfl | known
        · exact q
        · exact q.trans (before _ known)
      · simpa [insertStrict,rankedLT,p,q] using h

private theorem fold_mem (xs acc : List RankedLiteral) (v : RankedLiteral) :
    v ∈ xs.foldl (fun s x => insertStrict rankedLT x s) acc ↔ v ∈ xs ∨ v ∈ acc := by
  induction xs generalizing acc with
  | nil => simp
  | cons a as ih =>
    simp only [List.foldl_cons,ih,mem_insertRanked,List.mem_cons]
    tauto

theorem canonicalLits_mem (xs : List RankedLiteral) (x : RankedLiteral) :
    x ∈ canonicalLits xs ↔ x ∈ xs := by
  simp only [canonicalLits,strictSort,fold_mem,List.mem_nil_iff,or_false]

theorem canonicalLits_sorted (xs : List RankedLiteral) :
    (canonicalLits xs).Pairwise (fun a b => rankedValue a < rankedValue b) := by
  have h (ys acc : List RankedLiteral) (hs : acc.Pairwise (fun a b => rankedValue a < rankedValue b)) :
      (ys.foldl (fun s x => insertStrict rankedLT x s) acc).Pairwise
        (fun a b => rankedValue a < rankedValue b) := by
    induction ys generalizing acc with
    | nil => exact hs
    | cons i rest ih => exact ih _ (insertRanked_sorted i acc hs)
  exact h xs [] (by simp)

def rankedProjection {n : Nat} (l : Literal n) : RankedLiteral := (l.sign,l.index.val)

theorem rankedProjection_inj {n : Nat} : Function.Injective (@rankedProjection n) := by
  intro ⟨i,p⟩ ⟨j,q⟩ h
  have hi : i.val = j.val := congrArg Prod.snd h
  have hp : p = q := congrArg Prod.fst h
  rw [Fin.ext hi,hp]

theorem canonicalLits_exact {n : Nat} (c : List (Literal n)) :
    canonicalLits (c.map rankedProjection) = (CNFTrace.normalizeClause c).map rankedProjection := by
  let lt : RankedLiteral → RankedLiteral → Prop := fun a b => rankedValue a < rankedValue b
  letI : IsAntisymm RankedLiteral lt := ⟨fun _ _ h k => (lt_asymm h k).elim⟩
  letI : IsIrrefl RankedLiteral lt := ⟨fun _ h => (lt_irrefl _ h)⟩
  apply List.Sorted.eq_of_mem_iff (r:=lt) (canonicalLits_sorted _)
  · apply List.pairwise_map.mpr
    let zs := c.dedup.mergeSort (fun a b => decide (CNFTrace.signed a ≤ CNFTrace.signed b))
    have nd : zs.Nodup := (List.mergeSort_perm ..).nodup_iff.mpr (List.nodup_dedup _)
    have ord : zs.Pairwise (fun x y => CNFTrace.signed x ≤ CNFTrace.signed y) := by
      have rr := List.sorted_mergeSort
        (le := fun (a b : Literal n) => decide (CNFTrace.signed a ≤ CNFTrace.signed b))
        (fun a b c => by simp; omega) (fun a b => by simp; omega) c.dedup
      simpa only [decide_eq_true_eq,zs] using rr
    exact (ord.and (List.nodup_iff_pairwise_ne.mp nd)).imp (fun {a b} ⟨h,ne⟩ => by
      have z : CNFTrace.signed a ≠ CNFTrace.signed b := fun eq =>
        ne (rankedProjection_inj (rankedValue_injective eq))
      change CNFTrace.signed a < CNFTrace.signed b
      omega)
  · intro v
    simp only [canonicalLits_mem,List.mem_map,CNFTrace.mem_normalizeClause]

#print axioms canonicalLits_exact

end WidthPaper.ReductionComplete.Normalize

