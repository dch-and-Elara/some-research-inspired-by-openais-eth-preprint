import DensePrunedKeysSpec
import DenseSortedInsert

set_option autoImplicit false

namespace WidthPaper.ReductionComplete.Normalize

open ReadTwo

theorem mem_insertUnique (key member : Nat) (xs : List Nat) :
    member ∈ insertUnique key xs ↔ member = key ∨ member ∈ xs := by
  induction xs with
  | nil => simp [insertUnique]
  | cons a tail ih =>
    by_cases h : a < key
    · simp only [insertUnique,if_pos h,List.mem_cons,ih]
      tauto
    · by_cases q : key < a
      · simp [insertUnique,h,q]
      · have eq : a = key := by omega
        subst a
        simp [insertUnique]

theorem insertUnique_sorted (key : Nat) (xs : List Nat) (h : xs.Pairwise (· < ·)) :
    (insertUnique key xs).Pairwise (· < ·) := by
  induction xs with
  | nil => simp [insertUnique]
  | cons a tail ih =>
    obtain ⟨bound,sorted⟩ := List.pairwise_cons.mp h
    by_cases left : a < key
    · simp only [insertUnique,if_pos left,List.pairwise_cons]
      refine ⟨?_,ih sorted⟩
      intro q hq
      rcases (mem_insertUnique key q tail).mp hq with rfl | inside
      · exact left
      · exact bound _ inside
    · by_cases right : key < a
      · simp only [insertUnique,if_neg left,if_pos right,List.pairwise_cons]
        exact ⟨fun q eq => by
          rcases List.mem_cons.mp eq with rfl | inside
          · exact right
          · exact right.trans (bound _ inside),bound,sorted⟩
      · simp [insertUnique,left,right,h]

def sortedIDs (xs : List Nat) : List Nat := xs.foldl (fun acc key => insertUnique key acc) []

private theorem fold_mem (xs acc : List Nat) (v : Nat) :
    v ∈ xs.foldl (fun acc key => insertUnique key acc) acc ↔ v ∈ xs ∨ v ∈ acc := by
  induction xs generalizing acc with
  | nil => simp
  | cons h rest ih =>
    simp only [List.foldl_cons,ih,mem_insertUnique,List.mem_cons]
    tauto

private theorem fold_sorted (xs acc : List Nat) (h : acc.Pairwise (· < ·)) :
    (xs.foldl (fun acc key => insertUnique key acc) acc).Pairwise (· < ·) := by
  induction xs generalizing acc with
  | nil => exact h
  | cons a rest ih => exact ih _ (insertUnique_sorted a acc h)

theorem sortedIDs_exact (s : SAT3) :
    sortedIDs ((sourceKeys s.clauses).map Fin.val) =
      (Emitter.usedIDs (CanonicalTrace.prune s)).map Fin.val := by
  have S : (sortedIDs ((sourceKeys s.clauses).map Fin.val)).Pairwise (· < ·) :=
    fold_sorted _ [] (by simp)
  have R : ((Emitter.usedIDs (CanonicalTrace.prune s)).map Fin.val).Pairwise (· < ·) := by
    apply List.pairwise_map.mpr
    change (Emitter.usedIDs (CanonicalTrace.prune s)).Pairwise (fun a b => a.val < b.val)
    let xs := (CanonicalTrace.prune s).clauses.flatMap (List.map Literal.index)
    let ys := (xs.dedup).mergeSort (fun a b => decide (a.val ≤ b.val))
    have dn : ys.Nodup := (List.mergeSort_perm ..).nodup_iff.mpr (List.nodup_dedup _)
    have ord : ys.Pairwise (fun a b => a.val ≤ b.val) := by
      have hh := List.sorted_mergeSort
        (le := fun (a b : Fin s.n) => decide (a.val ≤ b.val))
        (fun a b c => by simp; omega)
        (fun a b => by simp; omega) xs.dedup
      simpa only [decide_eq_true_eq,ys] using hh
    exact (ord.and (List.nodup_iff_pairwise_ne.mp dn)).imp (fun {a b} ⟨h,ne⟩ => by
      have z : a.val ≠ b.val := fun a => ne (Fin.ext a)
      omega)
  exact List.Sorted.eq_of_mem_iff S R (fun v => by
    simp only [sortedIDs,fold_mem,List.mem_nil_iff,or_false,List.mem_map]
    constructor
    · rintro ⟨a,ha,rfl⟩
      exact ⟨a,(sourceKeys_mem s a).mp ha,rfl⟩
    · rintro ⟨a,ha,rfl⟩
      exact ⟨a,(sourceKeys_mem s a).mpr ha,rfl⟩)

theorem sortedIDs_wire (s : SAT3) :
    numericKeys (sortedIDs ((sourceKeys s.clauses).map Fin.val)) =
      DenseTable.keyWire (DenseRank.sparseKeys s) := by
  rw [sortedIDs_exact]
  simp [numericKeys,DenseTable.keyWire,DenseRank.sparseKeys,List.flatMap_map,Function.comp_def]

#print axioms insertUnique_sorted
#print axioms sortedIDs_exact
#print axioms sortedIDs_wire

end WidthPaper.ReductionComplete.Normalize

