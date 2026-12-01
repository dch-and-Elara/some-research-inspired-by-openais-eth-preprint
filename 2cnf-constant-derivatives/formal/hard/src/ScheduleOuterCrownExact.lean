import ScheduleOuterCrownRow

set_option autoImplicit false

namespace WidthPaper.ReductionComplete.Normalize

open FinalTail

open private WidthPaper.ReductionComplete.Normalize.outerPair from ScheduleOuterCrownRow

private abbrev edgePair := WidthPaper.ReductionComplete.Normalize.outerPair

theorem outerRowEdges_exact (n j k mate : Nat) :
    outerRowEdges n j k mate =
      (((List.range n).map (j+·)).filter fun i => i != mate).map fun i => edgePair i k := by
  induction n generalizing j with
  | zero => rfl
  | succ n ih =>
    rw [outerRowEdges,ih,List.range_succ_eq_map,List.map_cons,List.map_map,Nat.add_zero]
    have eq : (fun x => j + (x+1)) = (fun x => j+1+x) := by funext x; omega
    change _ = ((j :: (List.range n).map (fun x => j+(x+1))).filter
      (fun i => i != mate)).map (fun i => edgePair i k)
    rw [eq]
    by_cases e : j = mate <;> simp [e]

def outerNumeric (start top : Nat) (count i : Nat) : Emitter.RawCNF :=
  ((List.range count).map (i+·)).flatMap (fun j => outerRowEdges top 0 (top+j) (start+j))

/-- The endpoint of every row agrees with the actual outer crown.
The omitted mate is the unique matching slot. -/
theorem outerNumeric_exact (start top r : Nat) :
    outerNumeric start top r 0 = (outerEdges start top r).map fun e => [e.1,e.2] := by
  unfold outerNumeric outerEdges
  simp only [Nat.zero_add,List.map_flatMap,outerRowEdges_exact,List.map_map]
  have m₁ : (List.range r).map (fun x => x) = List.range r := List.map_id _
  have m₂ : (List.range top).map (fun x => x) = List.range top := List.map_id _
  rw [m₁]
  simp only [m₂]
  apply congrArg (fun f => (List.range r).flatMap f)
  funext i
  apply List.map_congr_left
  intro j hj
  have jb : j ∈ List.range top := List.mem_of_mem_filter hj
  have ht : j < top := List.mem_range.mp jb
  change edgePair j (top+i) = [(positiveEdge j (top+i)).1,(positiveEdge j (top+i)).2]
  have order : j ≤ top+i := by omega
  simp only [positiveEdge,Nat.min_eq_left order,Nat.max_eq_right order]
  rfl

#print axioms outerNumeric_exact

end WidthPaper.ReductionComplete.Normalize

