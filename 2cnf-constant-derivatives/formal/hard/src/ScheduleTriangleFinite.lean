import ScheduleTriangleBounds
import ScheduleTriangleExact

set_option autoImplicit false

namespace WidthPaper.ReductionComplete.Normalize

open CNFTrace CNFCompiler FinalTail

open private WidthPaper.FinalEmitter.finite_graph_of_bounds from FiniteGateRows in
open private WidthPaper.Emitter.finiteGraph from FunctionalEmitter in
/-- The two ordered numerical edge sections use exactly the vertices and
edge order of the paper's finite base graph. -/
theorem scheduledTriangle_exact (s : SAT3) (zero : Bool)
    (h : 0 < (normalized (CanonicalTrace.source s)).length) :
    let net := Emitter.scheduledNet (CanonicalTrace.source s) zero h
    let R := FinalEmitter.scheduledRawRows net
    let w := net.inputs+net.gates.size
    ∃ F : Emitter.WireCNF w,
      WidthPaper.Emitter.finiteGraph w R = some F ∧
        numericTriangleEdges w R = (Emitter.triangleInstance F 0).clauses.map
          (fun e => [(rawPair e).1,(rawPair e).2]) := by
  dsimp only
  let net := Emitter.scheduledNet (CanonicalTrace.source s) zero h
  let R := FinalEmitter.scheduledRawRows net
  let w := net.inputs+net.gates.size
  have ord : ∀ row ∈ R, ∀ l ∈ row, l.1 < w := (triangleSourceBounds s zero h).2.2
  obtain ⟨F,hF,ex⟩ := WidthPaper.FinalEmitter.finite_graph_of_bounds w R ord
  refine ⟨F,hF,?_⟩
  change numericTriangleEdges w R = (Emitter.triangleClauses F).map (fun e => [(rawPair e).1,(rawPair e).2])
  rw [← ex,numericTriangleEdges_exact]

#print axioms scheduledTriangle_exact

end WidthPaper.ReductionComplete.Normalize

