import ScheduleBagBroadcast
import TailEdges
import Mathlib.Data.List.Sort

set_option autoImplicit false

namespace WidthPaper.ReductionComplete.Normalize

open FinalTail

private theorem dedup_nodup (xs : List Nat) : xs.eraseDups.Nodup := by
  cases xs with
  | nil => simp
  | cons x xs =>
    rw [List.eraseDups_cons,List.nodup_cons]
    constructor
    · rw [mem_dedup]
      simp
    · exact dedup_nodup (xs.filter fun v => !(v == x))
termination_by xs.length
decreasing_by exact Nat.lt_succ_of_le (List.length_filter_le _ _)

private theorem crownOrder_sorted (start len finish : Nat)
    (bag : List Nat) (middle : Bool)
    (bagStrict : bag.Pairwise (· < ·))
    (levels : start+len ≤ finish)
    (positions : ∀ x ∈ bag, if middle then start+len ≤ x ∧ x < finish else x < start) :
    (if middle then ids start len++bag++ids finish len else bag++ids start len++ids finish len).Pairwise
      (· < ·) := by
  have p (a : Nat) : (ids a len).Pairwise (· < ·) := by
    unfold ids
    rw [List.pairwise_map]
    exact List.pairwise_lt_range.imp (fun h => Nat.add_lt_add_left h a)
  have guards : ∀ x ∈ ids start len, ∀ y ∈ ids finish len, x < y := by
    intro x hx y hy
    have a := (mem_ids ..).mp hx
    have b := (mem_ids ..).mp hy
    omega
  cases middle
  · change (bag++ids start len++ids finish len).Pairwise (· < ·)
    refine List.pairwise_append.mpr ⟨List.pairwise_append.mpr ⟨bagStrict,p _,?_⟩,p _,?_⟩
    · intro x hx y hy
      have a : x < start := positions x hx
      have b := (mem_ids ..).mp hy
      omega
    · intro x hx y hy
      rcases List.mem_append.mp hx with hx|hx
      · have a : x < start := positions x hx
        have b := (mem_ids ..).mp hy
        omega
      · exact guards x hx y hy
  · change (ids start len++bag++ids finish len).Pairwise (· < ·)
    refine List.pairwise_append.mpr ⟨List.pairwise_append.mpr ⟨p _,bagStrict,?_⟩,p _,?_⟩
    · intro x hx y hy
      have a := (mem_ids ..).mp hx
      have b : start+len ≤ y ∧ y < finish := positions y hy
      omega
    · intro x hx y hy
      rcases List.mem_append.mp hx with hx|hx
      · exact guards x hx y hy
      · have a : start+len ≤ x ∧ x < finish := positions x hx
        have b := (mem_ids ..).mp hy
        omega

/-- Strictly ordered canonical bags lie in one of the two local
intervals. Hence the physical concatenation agrees with the sorted
and deduplicated buffer of the original crown emitter. -/
theorem broadcastOrder_exact (start len finish : Nat)
    (bag : List Nat) (middle : Bool)
    (bagStrict : bag.Pairwise (· < ·))
    (levels : start+len ≤ finish)
    (positions : ∀ x ∈ bag, if middle then start+len ≤ x ∧ x < finish else x < start) :
    (bag++(ids start len++ids finish len)).eraseDups.mergeSort (· ≤ ·) =
      if middle then ids start len++bag++ids finish len else bag++ids start len++ids finish len := by
  let g := ids start len++ids finish len
  let sorted := (bag++g).eraseDups.mergeSort (· ≤ ·)
  let raw := if middle then ids start len++bag++ids finish len else bag++ids start len++ids finish len
  have a : sorted.Nodup := (List.mergeSort_perm ((bag++g).eraseDups) _).nodup_iff.mpr (dedup_nodup _)
  have strict : raw.Pairwise (· < ·) := crownOrder_sorted start len finish bag middle bagStrict levels positions
  have b : raw.Nodup := strict.imp (fun h => Nat.ne_of_lt h)
  have membership (v : Nat) : v ∈ sorted ↔ v ∈ raw := by
    change v ∈ (bag++g).eraseDups.mergeSort (· ≤ ·) ↔ v ∈ raw
    rw [mem_broadcast]
    cases middle <;> simp [raw,g,List.mem_append,or_left_comm]
  have perm : sorted.Perm raw := (List.perm_ext_iff_of_nodup a b).mpr membership
  exact List.eq_of_perm_of_sorted (r := (· ≤ ·)) perm
    (List.sorted_mergeSort' (· ≤ ·) _) (strict.imp (fun h => h.le))

#print axioms broadcastOrder_exact

end WidthPaper.ReductionComplete.Normalize

