import HostedInput

set_option autoImplicit false

namespace WidthPaper.ReductionComplete.Normalize

/-- Stable host grouping realizable by a bounded outer loop over old
bag numbers and a complete scan of the old edges in each iteration. -/
def hostBuckets {E : Type} (key : E → Nat) (count : Nat) (es : List E) : List E :=
  (List.range count).flatMap fun h => es.filter (fun e => decide (key e = h))

private theorem orderedPartition {E : Type} (key : E → Nat) (k : Nat) (es : List E)
    (ord : es.Pairwise (fun u v => key u ≤ key v)) :
    es.filter (fun e => decide (key e < k)) ++ es.filter (fun e => decide (k ≤ key e)) = es := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    obtain ⟨compare,tail⟩ := List.pairwise_cons.mp ord
    by_cases h : key e < k
    · have no : ¬ k ≤ key e := Nat.not_le_of_lt h
      simpa only [List.filter_cons,decide_eq_true h,decide_eq_false no,if_true,if_false,
        List.cons_append] using congrArg (List.cons e) (ih tail)
    · have yes : k ≤ key e := Nat.le_of_not_gt h
      have rest (x : E) (hx : x ∈ es) : k ≤ key x := yes.trans (compare x hx)
      have none : es.filter (fun x => decide (key x < k)) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro x hx
        exact fun h₀ => Nat.not_lt_of_ge (rest x hx) (of_decide_eq_true h₀)
      have all : es.filter (fun x => decide (k ≤ key x)) = es := by
        apply List.filter_eq_self.mpr
        intro x hx
        exact decide_eq_true (rest x hx)
      simp only [List.filter_cons,if_neg (by simpa using h : ¬decide (key e < k) = true),
        if_pos (decide_eq_true yes),none,all,List.nil_append]

private theorem sortedBuckets_eq {E : Type} (key : E → Nat) (n : Nat) (es : List E)
    (ord : es.Pairwise (fun u v => key u ≤ key v)) (fit : ∀ x ∈ es, key x < n) :
    hostBuckets key n es = es := by
  induction n generalizing es with
  | zero =>
    cases es with
    | nil => rfl
    | cons x xs => exact (Nat.not_lt_zero _ (fit x List.mem_cons_self)).elim
  | succ n ih =>
    let small := es.filter (fun x => decide (key x < n))
    let big := es.filter (fun x => decide (n ≤ key x))
    have split : small ++ big = es := orderedPartition key n es ord
    have fitSmall (x : E) (h : x ∈ small) : key x < n := by
      exact of_decide_eq_true (List.mem_filter.mp h).2
    have done : hostBuckets key n small = small := ih small (ord.filter _) fitSmall
    have smallBucket (k : Nat) (hk : k ∈ List.range n) :
        es.filter (fun x => decide (key x = k)) = small.filter (fun x => decide (key x = k)) := by
      unfold small
      rw [List.filter_filter]
      apply List.filter_congr
      intro x _
      by_cases e : key x = k
      · have lt : k < n := List.mem_range.mp hk
        simp [e,lt]
      · simp [e]
    have exchanged : hostBuckets key n es = hostBuckets key n small := by
      apply List.flatMap_congr
      exact smallBucket
    have tailBucket : es.filter (fun x => decide (key x = n)) = big := by
      apply List.filter_congr
      intro x hx
      have less := fit x hx
      by_cases eq : key x = n
      · simp [eq]
      · have no : ¬ n ≤ key x := by omega
        simp [eq,no]
    rw [hostBuckets,List.range_succ,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil]
    change hostBuckets key n es ++ es.filter (fun x => decide (key x = n)) = es
    rw [exchanged,done,tailBucket,split]

private theorem stableBucket {E : Type} (key : E → Nat) (es : List E) (h : Nat) :
    let rank := fun a b : E => decide (key a ≤ key b)
    (es.mergeSort rank).filter (fun e => decide (key e = h)) =
      es.filter (fun e => decide (key e = h)) := by
  dsimp only
  let p := fun e : E => decide (key e = h)
  let le := fun a b : E => decide (key a ≤ key b)
  have trans (a b c : E) : le a b → le b c → le a c := by
    intro ab bc
    exact decide_eq_true ((of_decide_eq_true ab : key a ≤ key b).trans
      (of_decide_eq_true bc : key b ≤ key c))
  have total (a b : E) : (le a b || le b a) = true := by
    simpa [le] using Nat.le_total (key a) (key b)
  have ord : (es.filter p).Pairwise fun a b => (le a b) = true := by
    apply List.pairwise_of_forall_mem_list
    intro a ha b hb
    have aa : key a = h := of_decide_eq_true (List.mem_filter.mp ha).2
    have bb : key b = h := of_decide_eq_true (List.mem_filter.mp hb).2
    simp [le,aa,bb]
  have keep : List.Sublist (es.filter p) (es.mergeSort le) :=
    List.sublist_mergeSort trans total ord List.filter_sublist
  have refin := keep.filter p
  have once : (es.filter p).filter p = es.filter p := by
    apply List.filter_eq_self.mpr
    intro e he
    exact (List.mem_filter.mp he).2
  rw [once] at refin
  have len := ((List.mergeSort_perm es le).filter p).length_eq
  exact (refin.eq_of_length len.symm).symm

/-- Exact order, not only a permutation: bounded stable bucket scanning
implements the same host sort including all tie order and duplicates. -/
theorem hostBuckets_eq_mergeSort {E : Type} (key : E → Nat) (n : Nat) (es : List E)
    (fit : ∀ x ∈ es, key x < n) :
    hostBuckets key n es = es.mergeSort (fun a b => decide (key a ≤ key b)) := by
  let le := fun a b : E => decide (key a ≤ key b)
  let sorted := es.mergeSort le
  have esFit : ∀ x ∈ sorted, key x < n := fun x h => fit x ((List.mergeSort_perm es le).mem_iff.mp h)
  have trans (a b c : E) : le a b → le b c → le a c := by
    intro ab bc
    exact decide_eq_true ((of_decide_eq_true ab : key a ≤ key b).trans
      (of_decide_eq_true bc : key b ≤ key c))
  have total (a b : E) : (le a b || le b a) = true := by simpa [le] using Nat.le_total (key a) (key b)
  have ord : sorted.Pairwise fun a b => key a ≤ key b := by
    simpa only [le,decide_eq_true_eq] using List.sorted_mergeSort trans total es
  have same : hostBuckets key n es = hostBuckets key n sorted := by
    apply List.flatMap_congr
    intro j _
    exact (stableBucket key es j).symm
  exact same.trans (sortedBuckets_eq key n sorted ord esFit)

open private WidthPaper.SignedLift.host from HostedInput

theorem hostBuckets_eq_ordered {N T : Nat} (es : List (Fin N × Fin N))
    (bags : Fin T → Finset (Fin N)) (cover : TwoCNFWidth.Covers (fun u v => (u,v) ∈ es) bags) :
    hostBuckets (fun e => (WidthPaper.SignedLift.host es bags cover e).val) T es =
      SignedLift.ordered es bags cover := by
  exact hostBuckets_eq_mergeSort _ T es (fun x _ => (WidthPaper.SignedLift.host es bags cover x).isLt)

#print axioms hostBuckets_eq_mergeSort
#print axioms hostBuckets_eq_ordered

end WidthPaper.ReductionComplete.Normalize
