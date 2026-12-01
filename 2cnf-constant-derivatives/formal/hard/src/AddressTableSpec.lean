import AddressKeyOrder
import AddressCanonicalRows
import DenseSortedSpec

set_option autoImplicit false

namespace WidthPaper.ReductionComplete.Normalize

private theorem rowsTrichotomy (c d : List RankedLiteral) :
    c = d ∨ rankedRowLT c d = true ∨ rankedRowLT d c = true := by
  induction c generalizing d with
  | nil => cases d <;> simp [rankedRowLT]
  | cons a as ih =>
    cases d with
    | nil => simp [rankedRowLT]
    | cons b bs =>
      by_cases same : a = b
      · subst b
        rcases ih bs with rfl | left | right
        · exact Or.inl rfl
        · exact Or.inr (Or.inl (by simpa only [rankedRowLT,if_pos rfl] using left))
        · exact Or.inr (Or.inr (by simpa only [rankedRowLT,if_pos rfl] using right))
      · have neq : rankedValue a ≠ rankedValue b := fun h => same (rankedValue_injective h)
        rcases lt_or_gt_of_ne neq with p | q
        · exact Or.inr (Or.inl (by simp only [rankedRowLT,if_neg same,decide_eq_true p]))
        · exact Or.inr (Or.inr (by simp only [rankedRowLT,if_neg (fun h => same h.symm : b ≠ a),decide_eq_true q]))

theorem rowKeyNumber_inj_on (n : Nat) (c d : List RankedLiteral)
    (hc : (rowKeyBits c).length ≤ n) (hd : (rowKeyBits d).length ≤ n) :
    rowKeyNumber n c = rowKeyNumber n d → c = d := by
  intro eq
  rcases rowsTrichotomy c d with h | before | after
  · exact h
  · rw [← rowKeyNumber_order n c d hc hd,eq] at before
    simp at before
  · rw [← rowKeyNumber_order n d c hd hc,eq] at after
    simp at after

private theorem rowLex_def (c d : List RankedLiteral) :
    CNFTrace.lexLE (c.map rankedValue) (d.map rankedValue) =
      (if c = d then true else rankedRowLT c d) := by
  induction c generalizing d with
  | nil => cases d <;> rfl
  | cons a as ih =>
    cases d with
    | nil => rfl
    | cons b bs =>
      by_cases e : a = b
      · subst b
        simpa only [List.map_cons,CNFTrace.lexLE,rankedRowLT,if_pos rfl,List.cons.injEq,true_and]
          using ih bs
      · have neq : rankedValue a ≠ rankedValue b := fun h => e (rankedValue_injective h)
        have ne : a::as ≠ b::bs := fun h => e (List.cons.inj h).1
        simp only [List.map_cons,CNFTrace.lexLE,rankedRowLT,if_neg neq,if_neg e,if_neg ne]

private theorem rowLex_number (n : Nat) (c d : List RankedLiteral)
    (hc : (rowKeyBits c).length ≤ n) (hd : (rowKeyBits d).length ≤ n) :
    CNFTrace.lexLE (c.map rankedValue) (d.map rankedValue) =
      decide (rowKeyNumber n c ≤ rowKeyNumber n d) := by
  rw [rowLex_def]
  by_cases h : c = d
  · subst d
    simp
  · rw [if_neg h,← rowKeyNumber_order n c d hc hd]
    have neq : rowKeyNumber n c ≠ rowKeyNumber n d := fun e => h (rowKeyNumber_inj_on n c d hc hd e)
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    omega

private theorem rowLex_trans (a b c : List RankedLiteral)
    (ab : CNFTrace.lexLE (a.map rankedValue) (b.map rankedValue) = true)
    (bc : CNFTrace.lexLE (b.map rankedValue) (c.map rankedValue) = true) :
    CNFTrace.lexLE (a.map rankedValue) (c.map rankedValue) = true := by
  let n := (rowKeyBits a).length+(rowKeyBits b).length+(rowKeyBits c).length
  have aa : (rowKeyBits a).length ≤ n := by dsimp [n]; omega
  have bb : (rowKeyBits b).length ≤ n := by dsimp [n]; omega
  have cc : (rowKeyBits c).length ≤ n := by dsimp [n]; omega
  rw [rowLex_number n a b aa bb,decide_eq_true_eq] at ab
  rw [rowLex_number n b c bb cc,decide_eq_true_eq] at bc
  rw [rowLex_number n a c aa cc,decide_eq_true_eq]
  exact ab.trans bc

private theorem rowLex_total (a b : List RankedLiteral) :
    (CNFTrace.lexLE (a.map rankedValue) (b.map rankedValue) ||
        CNFTrace.lexLE (b.map rankedValue) (a.map rankedValue)) = true := by
  let n := (rowKeyBits a).length+(rowKeyBits b).length
  have aa : (rowKeyBits a).length ≤ n := Nat.le_add_right _ _
  have bb : (rowKeyBits b).length ≤ n := Nat.le_add_left _ _
  rw [rowLex_number n a b aa bb,rowLex_number n b a bb aa,Bool.or_eq_true,decide_eq_true_eq,decide_eq_true_eq]
  exact le_total _ _

private theorem projList_inj {n : Nat} :
    Function.Injective (List.map (@rankedProjection n)) := by
  intro a b h
  induction a generalizing b with
  | nil =>
    cases b with
    | nil => rfl
    | cons x xs => simp at h
  | cons x xs ih =>
    cases b with
    | nil => simp at h
    | cons y ys =>
      obtain ⟨q,tail⟩ := List.cons.inj h
      rw [rankedProjection_inj q,ih tail]

private theorem signed_map {n : Nat} (c : List (Literal n)) :
    (c.map rankedProjection).map rankedValue = c.map CNFTrace.signed := by
  rw [List.map_map]
  rfl

theorem emitterRows_sorted (s : SAT3) :
    (emitterRows s).Pairwise (fun a b => rankedRowLT a b = true) := by
  let p := CanonicalTrace.source s
  let xs := (((p.clauses.map CNFTrace.normalizeClause).filter fun c => !CNFTrace.tautological c).dedup)
  let cmp : List (Literal p.n) → List (Literal p.n) → Bool := fun a b =>
    CNFTrace.lexLE (a.map CNFTrace.signed) (b.map CNFTrace.signed)
  have lift_cmp (a b : List (Literal p.n)) :
      cmp a b = CNFTrace.lexLE ((a.map rankedProjection).map rankedValue)
        ((b.map rankedProjection).map rankedValue) := by simp only [cmp,signed_map]
  have sorted : (xs.mergeSort cmp).Pairwise (fun a b => cmp a b = true) :=
    List.sorted_mergeSort
      (fun a b c h₁ h₂ => by
        rw [lift_cmp] at h₁ h₂ ⊢
        exact rowLex_trans _ _ _ h₁ h₂)
      (fun a b => by simp only [lift_cmp]; exact rowLex_total _ _) xs
  have unique : (xs.mergeSort cmp).Nodup :=
    (List.mergeSort_perm ..).nodup_iff.mpr (List.nodup_dedup _)
  apply List.pairwise_map.mpr
  exact (sorted.and (List.nodup_iff_pairwise_ne.mp unique)).imp (fun {a b} ⟨h,ne⟩ => by
    rw [lift_cmp,rowLex_def,if_neg (fun eq => ne (projList_inj eq))] at h
    exact h)

private theorem sortedIDs_ordered (xs : List Nat) : (sortedIDs xs).Pairwise (· < ·) := by
  have h (ys acc : List Nat) (ha : acc.Pairwise (· < ·)) :
      (ys.foldl (fun z x => insertUnique x z) acc).Pairwise (· < ·) := by
    induction ys generalizing acc with
    | nil => exact ha
    | cons y ys ih => exact ih _ (insertUnique_sorted y acc ha)
  exact h xs [] (by simp)

private theorem sortedIDs_member (xs : List Nat) (v : Nat) : v ∈ sortedIDs xs ↔ v ∈ xs := by
  have h (ys acc : List Nat) : v ∈ ys.foldl (fun z x => insertUnique x z) acc ↔ v ∈ ys ∨ v ∈ acc := by
    induction ys generalizing acc with
    | nil => simp
    | cons y ys ih =>
      simp only [List.foldl_cons,ih,mem_insertUnique,List.mem_cons]
      tauto
  simp only [sortedIDs,h,List.mem_nil_iff,or_false]

theorem sortedEmitterKeys (s : SAT3) (width : Nat)
    (fit : ∀ c ∈ (sourceRankRows s).map canonicalLits, (rowKeyBits c).length ≤ width) :
    sortedIDs (((sourceRankRows s).map canonicalLits).map (rowKeyNumber width)) =
      (emitterRows s).map (rowKeyNumber width) := by
  have bounded (c : List RankedLiteral) (h : c ∈ emitterRows s) :=
    fit c ((emitterRows_mem s c).mpr h)
  apply List.Sorted.eq_of_mem_iff (r := (· < ·)) (sortedIDs_ordered _)
  · apply List.pairwise_map.mpr
    apply List.Pairwise.imp_mem.mpr
    apply (List.Pairwise.imp_mem.mp (emitterRows_sorted s)).imp
    intro a b h ha hb
    specialize h ha hb
    rw [← rowKeyNumber_order width a b (bounded a ha) (bounded b hb),decide_eq_true_eq] at h
    exact h
  · intro v
    rw [sortedIDs_member]
    constructor
    · intro h
      obtain ⟨c,hc,rfl⟩ := List.mem_map.mp h
      exact List.mem_map.mpr ⟨c,(emitterRows_mem s c).mp hc,rfl⟩
    · intro h
      obtain ⟨c,hc,rfl⟩ := List.mem_map.mp h
      exact List.mem_map.mpr ⟨c,(emitterRows_mem s c).mpr hc,rfl⟩

#print axioms emitterRows_sorted
#print axioms sortedEmitterKeys

end WidthPaper.ReductionComplete.Normalize

