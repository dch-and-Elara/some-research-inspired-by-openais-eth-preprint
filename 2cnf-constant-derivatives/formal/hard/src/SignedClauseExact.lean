import RawSignedMatching
import ScheduleSignedRingsExact
import ExplicitFields

set_option autoImplicit false

namespace WidthPaper.ReductionComplete.Normalize

open FinalHard.Blocks StackWire ReadTwo SignedLift Emitter CNFTrace
open CopyParity CopyParity.CNF

private def bareVisit {N : Nat} (v : Fin N × Bool) : Nat × Bool := (v.1.val,v.2)

theorem signedVisits_eq {N : Nat} (E : List (Fin N × Fin N)) :
    visits (E.map bareEdgeIds) = (visits E).map bareVisit := by
  induction E with
  | nil => rfl
  | cons e E ih =>
    rcases e with ⟨u,v⟩
    simp_all [visits,bareEdgeIds,bareVisit]

theorem rankAt_bare {N : Nat} (E : List (Fin N × Fin N)) (i : Fin E.length)
    (a : Bool) :
    rankAt (E.map bareEdgeIds) ⟨i.val,by simpa only [List.length_map] using i.isLt⟩ a = rankAt E i a := by
  unfold rankAt rank
  rw [signedVisits_eq,← List.map_take,List.countP_map]
  cases a <;> simp [bareEdgeIds,bareVisit,Function.comp_def,Fin.val_inj]

def rawPathClauses (x : PathInstance) : Emitter.RawCNF :=
  x.clauses.map fun e => [(e.1.index.val,e.1.sign),(e.2.index.val,e.2.sign)]

theorem numbered_value {N L : Nat} (v : CycleCopy (Fin N) L) :
    (numbering N L v).val = v.1.val*(L+1)+v.2.val := by
  change v.2.val+(L+1)*v.1.val = _
  rw [Nat.add_comm,Nat.mul_comm (L+1)]

/-- Exact arithmetic agreement with the dependent route numbers on the
same ordered edge position. -/
theorem matchingRows_exact {N L S Δ : Nat} (E : List (Fin N × Fin N))
    (hS : 2 ≤ S) (fits : ∀ v, degree E v ≤ Δ) (size : L+1 = block S Δ) :
    matchingRows (E.map bareEdgeIds) (L+1) S =
      (portClauses (routes E hS fits size)).map fun c =>
        [((numbering N L c.1.1).val,c.1.2),((numbering N L c.2.1).val,c.2.2)] := by
  apply List.ext_getElem
  · simp [matchingRows,portClauses,routes]
  · intro i hi hj
    have h : i < E.length := by simpa only [matchingRows,List.length_ofFn,List.length_map] using hi
    let j : Fin E.length := ⟨i,h⟩
    let k : Fin (E.map bareEdgeIds).length := ⟨i,by simpa only [List.length_map] using h⟩
    have D₀ := rankAt_bare E j false
    have D₁ := rankAt_bare E j true
    change rankAt (E.map bareEdgeIds) k false = rankAt E j false at D₀
    change rankAt (E.map bareEdgeIds) k true = rankAt E j true at D₁
    simp only [matchingRows,portClauses,routes,List.getElem_map,List.getElem_ofFn]
    change
      positiveRow (((E.map bareEdgeIds)[i]'k.isLt).1*(L+1)+S*rankAt (E.map bareEdgeIds) k false)
        (((E.map bareEdgeIds)[i]'k.isLt).2*(L+1)+S*rankAt (E.map bareEdgeIds) k true+1) =
      [((numbering N L (route E hS fits size j false)).val,true),
       ((numbering N L (route E hS fits size j true)).val,true)]
    rw [D₀,D₁,numbered_value,numbered_value]
    simp [List.getElem_map,route,bareEdgeIds,positiveRow,j,Nat.add_assoc]

/-- The frozen signed instance's actual ordered clause list is exactly two
charged streams: the matching rows followed by the cyclic implications. -/
theorem rawPathClauses_lift (old : PathInstance) (p : old.ValidPath) (unit : old.UnitFree)
    (hne : old.clauses ≠ []) (g : Nat) (z : Bool) :
    rawPathClauses (liftNumbered old p unit hne g z) =
      matchingRows (scheduledEdges old p) (signedCopies old p g) (fixedStride (max 3 g)) ++
        allRingRows (signedCopies old p g) old.n 0 := by
  let E := oldSorted old p
  let G := max 3 g
  let L := cycleLast G E
  let h := ordered_nonempty (oldEdges old) (oldBagsOf old) (oldBagsOf_cover old p) (oldEdges_nonempty old hne)
  let HS := fixedStride_min G
  let HF := degree_le_max E
  let HL := fixed_block G h
  let P := routes E HS HF HL
  let shape := numbering old.n L
  have BW : L+1 = signedCopies old p g := HL
  have left := matchingRows_exact E HS HF HL
  have right := allRingRows_exact old.n L
  simp only [rawPathClauses,liftNumbered,emitSignedFromBags,emitCompactFields,formulaInstance,List.map_map]
  change (explicitClauses P).map (fun c => [((shape c.1.1).val,c.1.2),((shape c.2.1).val,c.2.2)]) =
    matchingRows (E.map bareEdgeIds) (signedCopies old p g) (fixedStride G) ++
      allRingRows (signedCopies old p g) old.n 0
  rw [← BW,explicitClauses,List.map_append]
  exact congrArg₂ List.append left.symm right.symm

#print axioms rankAt_bare
#print axioms matchingRows_exact
#print axioms rawPathClauses_lift

end WidthPaper.ReductionComplete.Normalize

