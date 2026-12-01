import ExplicitFields
import Mathlib.Data.List.Sort

set_option autoImplicit false

namespace WidthPaper.ReductionComplete.Normalize

open SignedLift CopyParity CopyParity.CNF CNFLayout

/-- Numerically scan every possible tick but retain only the real signed
schedule's entered-copy, closing-implication, and matching-edge events. -/
def physicalEventOrder {N L T M : Nat} (W : Walk (Fin N) L T) (edge : Fin M → Fin T) :
    List (Fin T) :=
  (List.finRange T).filter fun t => decide (t ∈ eventTimes W edge)

theorem physicalEventOrder_exact {N L T M : Nat} (W : Walk (Fin N) L T)
    (edge : Fin M → Fin T) :
    physicalEventOrder W edge = List.ofFn (eventAt W edge) := by
  let A := physicalEventOrder W edge
  let B := List.ofFn (eventAt W edge)
  let X := eventTimes W edge
  let tick := X.orderIsoOfFin rfl
  have nA : A.Nodup := (List.nodup_finRange _).filter _
  have nB : B.Nodup := List.nodup_ofFn_ofInjective (fun i j h =>
    tick.injective (Subtype.ext h))
  have pp : A.Perm B := by
    apply (List.perm_ext_iff_of_nodup nA nB).mpr
    intro t
    have a : t ∈ A ↔ t ∈ X := by simp [A,X,physicalEventOrder]
    have b : t ∈ B ↔ t ∈ X := by
      rw [show B = List.ofFn (eventAt W edge) from rfl,List.mem_ofFn]
      constructor
      · rintro ⟨i,rfl⟩
        exact (tick i).property
      · intro h
        exact ⟨tick.symm ⟨t,h⟩,congrArg Subtype.val (tick.apply_symm_apply ⟨t,h⟩)⟩
    exact a.trans b.symm
  have base : (List.finRange T).Pairwise (fun a b => a ≤ b) := by
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    simpa using Nat.le_of_lt hij
  have sa : A.Pairwise (fun a b => a ≤ b) := base.filter _
  have sb : B.Pairwise (fun a b => a ≤ b) := by
    apply List.pairwise_ofFn.mpr
    intro i j h
    exact tick.monotone h.le
  exact List.eq_of_perm_of_sorted pp sa sb

/-- Exact retained bags in the original physical copy order. This is not
an enlarged decomposition: only the original compact event rows survive. -/
def physicalBagRows {N L T M : Nat} (W : Walk (Fin N) L T) (edge : Fin M → Fin T) :
    List (List (CycleCopy (Fin N) L)) :=
  (physicalEventOrder W edge).map (explicitBag W)

theorem physicalBagRows_exact {N L T M : Nat} (W : Walk (Fin N) L T) (edge : Fin M → Fin T) :
    physicalBagRows W edge = List.ofFn (explicitBag (compactWalk W edge)) := by
  rw [physicalBagRows,physicalEventOrder_exact,List.map_ofFn]
  apply congrArg List.ofFn
  funext t
  unfold explicitBag
  apply List.filter_congr
  intro p _
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  exact (compact_alive W edge t p).symm

#print axioms physicalEventOrder_exact
#print axioms physicalBagRows_exact

end WidthPaper.ReductionComplete.Normalize

