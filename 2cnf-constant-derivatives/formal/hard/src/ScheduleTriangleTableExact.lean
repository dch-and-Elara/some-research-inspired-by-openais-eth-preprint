import ScheduleTriangleTableLoop

set_option autoImplicit false

namespace WidthPaper.ReductionComplete.Normalize

open Emitter FinalTail

theorem numericTriangleBag_sorted (F : RawCNF) (w t : Nat) :
    (numericTriangleBag w t F).Pairwise (· < ·) := by
  unfold numericTriangleBag
  rw [List.pairwise_flatMap]
  constructor
  · intro a _
    simp [List.pairwise_cons]
  · have h : (triangleBagBlocks w t F).Pairwise (· < ·) :=
      List.pairwise_lt_range.filter _
    apply h.imp
    intro a b hab x hx y hy
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx hy
    rcases hx with rfl|rfl|rfl <;> rcases hy with rfl|rfl|rfl <;> omega

theorem numericTriangleBag_below (F : RawCNF) (w t : Nat) :
    ∀ v ∈ numericTriangleBag w t F, v < 3*(w+F.length) := by
  intro v hv
  obtain ⟨i,hi,hv⟩ := List.mem_flatMap.mp hv
  have h := List.mem_range.mp (List.mem_of_mem_filter hi)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl <;> omega

theorem triangleBroadcastBags_exact (F : RawCNF) (w start len finish : Nat)
    (lower : 3*(w+F.length) ≤ start) (upper : start+len ≤ finish) :
    triangleBroadcastBags F w 0 (F.length+w) (ids start len) (ids finish len) =
      broadcast (ids start len++ids finish len) (numericTriangleBags w F) := by
  have span (t : Nat) : ∀ v ∈ numericTriangleBag w t F, v < start :=
    fun v hv => (numericTriangleBag_below F w t v hv).trans_le lower
  have h : ids 0 (F.length+w) = List.range (F.length+w) := by simp [ids]
  rw [triangleBroadcastBags,h,broadcast,numericTriangleBags,List.map_map]
  apply List.map_congr_left
  intro t _
  exact (broadcastOrder_exact start len finish (numericTriangleBag w t F) false
    (numericTriangleBag_sorted F w t) upper (span t)).symm

#print axioms triangleBroadcastBags_exact

end WidthPaper.ReductionComplete.Normalize

