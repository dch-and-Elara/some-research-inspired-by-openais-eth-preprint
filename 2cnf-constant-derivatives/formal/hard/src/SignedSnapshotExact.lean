import SignedIntervalSnapshot
import SignedIntervalStops

set_option autoImplicit false

namespace WidthPaper.ReductionComplete.Normalize

open CopyParity.CNF CNFLayout SignedLift

def timedIntervalRow {N L T : Nat} (W : Walk (Fin N) L T) (p : CycleCopy (Fin N) L) :
    NumericInterval :=
  ⟨(numbering N L p).val,(W.enter p.1 p.2).val,(stop W p.1 p.2).val⟩

def scheduleIntervals {N L T : Nat} (W : Walk (Fin N) L T) : List NumericInterval :=
  ((List.finRange (N*(L+1))).map (numbering N L).symm).map (timedIntervalRow W)

def scheduleEndpoints {N L T M : Nat} (W : Walk (Fin N) L T) (edge : Fin M → Fin T) : List Nat :=
  (scheduleIntervals W).flatMap (fun r => [r.enterAt,r.stopAt])++
    (List.finRange M).map (fun i => (edge i).val)

theorem scheduleIntervals_active {N L T : Nat} (W : Walk (Fin N) L T) (t : Fin T) :
    activeIds (scheduleIntervals W) t.val =
      (explicitBag W t).map (fun p => (numbering N L p).val) := by
  rw [activeIds,scheduleIntervals,List.filter_map,List.map_map]
  rfl

theorem scheduleEndpoints_exact {N L T M : Nat} (W : Walk (Fin N) L T)
    (edge : Fin M → Fin T) (t : Fin T) :
    t.val ∈ scheduleEndpoints W edge ↔ t ∈ eventTimes W edge := by
  rw [eventTimes_iff_inclusive_endpoints]
  simp only [scheduleEndpoints,List.mem_append,List.mem_flatMap,List.mem_map,
    List.mem_finRange,true_and]
  constructor
  · rintro (⟨r,hr,h⟩ | ⟨i,h⟩)
    · unfold scheduleIntervals at hr
      simp only [List.mem_map,List.mem_finRange,true_and] at hr
      obtain ⟨p,_,rfl⟩ := hr
      simp only [timedIntervalRow,List.mem_cons,List.not_mem_nil,or_false] at h
      exact Or.inl ⟨p, h.imp (fun a => Fin.ext a.symm) (fun a => Fin.ext a.symm)⟩
    · exact Or.inr ⟨i,Fin.ext h⟩
  · rintro (⟨p,h⟩ | ⟨i,h⟩)
    · refine Or.inl ⟨timedIntervalRow W p,?_,?_⟩
      · unfold scheduleIntervals
        apply List.mem_map.mpr
        refine ⟨p,?_,rfl⟩
        exact List.mem_map.mpr ⟨numbering N L p,List.mem_finRange _,
          (numbering N L).symm_apply_apply p⟩
      · simp only [timedIntervalRow,List.mem_cons,List.not_mem_nil,or_false]
        exact h.imp (fun a => congrArg Fin.val a.symm) (fun a => congrArg Fin.val a.symm)
    · exact Or.inr ⟨i,congrArg Fin.val h⟩

/-- Scanning only ticks represented on the concrete endpoint tape, then
filtering the actual interval tape, yields the exact frozen compact
path bags (including the numeric copy order, not merely a permutation). -/
theorem scheduleIntervals_compact {N L T M : Nat} (W : Walk (Fin N) L T)
    (edge : Fin M → Fin T) :
    ((List.finRange T).filter (fun t => decide (t.val ∈ scheduleEndpoints W edge))).map
      (fun t => activeIds (scheduleIntervals W) t.val) =
      (List.ofFn (explicitBag (compactWalk W edge))).map
        (List.map (fun p => (numbering N L p).val)) := by
  have same : (List.finRange T).filter (fun t => decide (t.val ∈ scheduleEndpoints W edge)) =
      physicalEventOrder W edge := by
    unfold physicalEventOrder
    apply List.filter_congr
    intro t _
    exact Bool.eq_iff_iff.mpr (by
      simp only [decide_eq_true_eq]
      exact scheduleEndpoints_exact W edge t)
  rw [same,← physicalBagRows_exact W edge,physicalBagRows,List.map_map]
  apply List.map_congr_left
  intro t _
  exact scheduleIntervals_active W t

#print axioms scheduleIntervals_active
#print axioms scheduleEndpoints_exact
#print axioms scheduleIntervals_compact
end WidthPaper.ReductionComplete.Normalize
