import Endpoints
import BinarySAT
import OutputOrder

namespace WidthPaper

open CopyParity CopyParity.CNF

abbrev EmittedVertices (s : SAT3) (zero : Bool) :=
  Fin (CNFTrace.compile s zero).finite.elems.card

def clausePorts {V : Type} (es : List (V × V)) : List (PortEdge V 0) :=
  es.map fun e => (⟨e.1,0⟩,⟨e.2,0⟩)

theorem own_clausePorts {V : Type} [DecidableEq V] (es : List (V × V)) :
    CNFLayout.PortEdgesAgree es.toFinset (clausePorts es) := by
  constructor
  · intro e he
    obtain ⟨edge,hedge,rfl⟩ := List.mem_map.mp he
    exact Or.inl (List.mem_toFinset.mpr hedge)
  · intro u v h
    exact ⟨(⟨u,0⟩,⟨v,0⟩),List.mem_map.mpr ⟨(u,v),List.mem_toFinset.mp h,rfl⟩,
      Or.inl ⟨rfl,rfl⟩⟩

/-- A numerical positive formula with the exact ordered emitted edges.
Its bags are supplied separately by the layout construction. -/
noncomputable def tracePositive (s : SAT3) (zero : Bool)
    (bags : List (List (EmittedVertices s zero))) : PathInstance :=
  formulaInstance (Equiv.refl _) (originalClauses (clausePorts (CNFTrace.emitList s zero)))
    (CNFTrace.compile s zero).threshold bags

theorem tracePositive_iff_encoded_sat (s : SAT3) (zero : Bool)
    (bags : List (List (EmittedVertices s zero))) :
    let target : ZMod 2 := if zero then 0 else 1
    (tracePositive s zero bags).yes target ↔ SAT3Language s.word := by
  have hsem := original_formula_yes _ _ (own_clausePorts (CNFTrace.emitList s zero))
    (CNFTrace.compile s zero).threshold (if zero then 0 else 1)
  dsimp only
  rw [tracePositive,formulaInstance_yes,sat3_language_encoded]
  apply hsem.trans
  cases zero
  · exact CNFTrace.emitList_one_iff s
  · exact CNFTrace.emitList_zero_iff s

/-- Both signed decisions begin at the concrete ordered source compiler.
The remaining prerequisites describe the port layout and clause order. -/
theorem traceSigned_iff_encoded_sat {L n : Nat} (s : SAT3) (zero : Bool)
    (number : CycleCopy (EmittedVertices s zero) L ≃ Fin n)
    (ports : List (PortEdge (EmittedVertices s zero) L))
    (hports : ports ≠ [])
    (he : CNFLayout.PortEdgesAgree (CNFTrace.emitList s zero).toFinset ports)
    (F : Formula (CycleCopy (EmittedVertices s zero) L))
    (hF : F.Perm (portCycleFormula ports))
    (bags : List (List (CycleCopy (EmittedVertices s zero) L))) :
    let target : ZMod 2 := if zero then 0 else 1
    let N := (CNFTrace.compile s zero).finite.elems.card
    let K := (CNFTrace.compile s zero).threshold
    let B := if zero then (L+1)*K else N*(L+1)-N+K
    (formulaInstance number F B bags).yes target ↔ SAT3Language s.word := by
  have h := emitted_compilerGraph_iff _ number ports hports he F hF bags
    (CNFTrace.compile s zero).threshold zero
  rw [sat3_language_encoded]
  cases zero
  · simpa only [Fintype.card_fin] using h.trans (CNFTrace.emitList_one_iff s)
  · exact h.trans (CNFTrace.emitList_zero_iff s)

end WidthPaper

#print axioms WidthPaper.tracePositive_iff_encoded_sat
#print axioms WidthPaper.traceSigned_iff_encoded_sat
