import SchedulePositiveEdgeRun
import SchedulePositiveEdgeExact

set_option autoImplicit false

namespace WidthPaper.ReductionComplete.Normalize

open ReadTwo CNFTrace CNFCompiler Emitter FinalTail

open private WidthPaper.Emitter.finiteGraph from FunctionalEmitter
open private WidthPaper.FinalEmitter.finite_graph_of_bounds from FiniteGateRows

set_option maxHeartbeats 1800000 in
/-- The physical edge writer returns the exact data that the normative
positive reduction feeds to its edge normalization routine. -/
theorem uniformPositiveTailEdges (zero : Bool) :
    ∃ C e : Nat, ∀ (s : SAT3) (live : CNFTrace.live (CanonicalTrace.source s)),
      let p := CanonicalTrace.source s
      let net := Emitter.scheduledNet p zero (Nat.zero_lt_of_lt live.2)
      let w := net.inputs+net.gates.size
      let F := FinalEmitter.scheduledRawRows net
      ∃ f : WireCNF w,
        WidthPaper.Emitter.finiteGraph w F = some f ∧
        ∃ t ≤ C*(s.word.length+1)^e,
          let g := rawLayoutOf (triangleInstance f 0)
          let edges := positiveRawEdges g net.inputs p.n zero
          (positiveEdgeSourceMachine zero).Runs ((positiveEdgeSourceMachine zero).initial s.word) t
            (numericCNFWire (edges.map fun edge => [edge.1,edge.2])) ∧
          (tailFields g net.inputs p.n zero).edges.toList = orderedEdges edges := by
  obtain ⟨C,e,runBound⟩ := uniformPositiveEdgeSource zero
  refine ⟨C,e,?_⟩
  intro s live
  dsimp only
  let p := CanonicalTrace.source s
  let pos := Nat.zero_lt_of_lt live.2
  let net := Emitter.scheduledNet p zero pos
  let w := net.inputs+net.gates.size
  let F := FinalEmitter.scheduledRawRows net
  have inside := (triangleSourceBounds s zero pos).2.2
  obtain ⟨f,hf,rows⟩ := WidthPaper.FinalEmitter.finite_graph_of_bounds w F inside
  let g := rawLayoutOf (triangleInstance f 0)
  have length : f.length = F.length := by simpa using congrArg List.length rows
  have ng : g.n = 3*(w+F.length) :=
    congrArg (fun v => 3*(w+v)) length
  have base : numericTriangleEdges w F = g.edges.toList.map (fun edge => [edge.1,edge.2]) := by
    rw [← rows,numericTriangleEdges_exact]
    simp only [g,rawLayoutOf,List.toList_toArray,List.map_map,Function.comp_def]
    rfl
  have eq := positiveEdgeWord_exact w net.inputs p.n F zero g ng base (Nat.le_add_right _ _)
  obtain ⟨t,ht,run⟩ := runBound s live
  rw [eq] at run
  exact ⟨f,hf,t,ht,run,positiveRawEdges_ordered g net.inputs p.n zero⟩

#print axioms uniformPositiveTailEdges

end WidthPaper.ReductionComplete.Normalize
