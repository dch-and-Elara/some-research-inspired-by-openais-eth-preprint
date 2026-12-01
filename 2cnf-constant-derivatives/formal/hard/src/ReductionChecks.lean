import TailSource
import TailBudget
import Mathlib.Data.List.FinRange

set_option autoImplicit false

namespace WidthPaper.ReductionComplete

open Emitter FinalTail

/-- The positive validator checks exactly positive signs and different endpoints. -/
theorem checkPositive_complete {x : PathInstance} (p : x.Positive) (u : x.UnitFree) :
    checkPositive x = true := by
  apply List.all_eq_true.mpr
  intro e he
  simp [(p e he).1,(p e he).2,u e he]

private theorem occurrence_mem (x : PathInstance) (v : Fin x.n)
    (i : Fin x.bags.length) :
    i ∈ occurrences x v ↔ v ∈ x.bags.get i := by
  simp [occurrences]

/-- Every valid path decomposition passes the existing numerical checker. -/
theorem checkPath_complete {x : PathInstance} (h : x.ValidPath) : checkPath x = true := by
  rw [checkPath,Bool.and_eq_true]
  constructor
  · apply List.all_eq_true.mpr
    intro v _
    obtain ⟨t,ht⟩ := h.1 v
    have hmem := (occurrence_mem x v t).mpr ht
    have sorted : (occurrences x v).Pairwise (· ≤ ·) := by
      apply List.Pairwise.filter
      exact List.pairwise_le_finRange _
    unfold checkVertex
    split
    · rename_i he
      simp [he] at hmem
    · rename_i lo rest he
      let hi := rest.getLastD lo
      have hlo : lo ∈ occurrences x v := by simp [he]
      have hn : lo :: rest ≠ [] := by simp
      have hlast : (lo :: rest).getLast hn = hi := by
        cases rest <;> rfl
      have hhi : hi ∈ occurrences x v := by
        rw [he,← hlast]
        exact List.getLast_mem hn
      have hsorted : (lo :: rest).Pairwise (· ≤ ·) := he ▸ sorted
      have hmin : ∀ i ∈ occurrences x v, lo ≤ i := by
        intro i hm
        rw [he,List.mem_cons] at hm
        exact hm.elim (fun e => e ▸ le_rfl) ((List.pairwise_cons.mp hsorted).1 i)
      have hmax : ∀ i ∈ occurrences x v, i ≤ hi := by
        intro i hm

        rw [← hlast]
        exact hsorted.rel_getLast (he ▸ hm)
      rw [Bool.and_eq_true]
      refine ⟨decide_eq_true (hmin _ hhi),?_⟩
      apply List.all_eq_true.mpr
      intro i _
      simp only [beq_iff_eq,decide_eq_decide]
      constructor
      · intro hv
        exact ⟨hmin _ ((occurrence_mem x v i).mpr hv),
          hmax _ ((occurrence_mem x v i).mpr hv)⟩
      · intro hrs
        exact h.2.2 v lo i hi hrs.1 hrs.2
          ((occurrence_mem x v lo).mp hlo) ((occurrence_mem x v hi).mp hhi)
  · apply List.all_eq_true.mpr
    intro e he
    obtain ⟨i,hi⟩ := h.2.1 e he
    exact List.any_eq_true.mpr ⟨x.bags.get i,List.get_mem ..,decide_eq_true hi⟩

theorem checked_positive_of_valid {s : SAT3} {z : Bool} {x : PathInstance}
    (emitted : emitFunctional s z false = some x)
    (valid : x.ValidPath) (positive : x.Positive) (unitFree : x.UnitFree) :
    checkedEmitter s z false = some x := by
  simp [checked_of_functional emitted,checkPath_complete valid,
    checkPositive_complete positive unitFree]

#print axioms checkPositive_complete
#print axioms checkPath_complete
#print axioms checked_positive_of_valid

end WidthPaper.ReductionComplete



