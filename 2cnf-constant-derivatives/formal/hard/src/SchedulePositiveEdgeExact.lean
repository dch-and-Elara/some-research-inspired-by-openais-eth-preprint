import SchedulePositiveEdgeSource
import ScheduleTriangleFinite
import TailWord

set_option autoImplicit false

namespace WidthPaper.ReductionComplete.Normalize

open ReadTwo CNFTrace CNFCompiler FinalTail Emitter

def positiveRawEdges (g : RawLayout) (inputs n : Nat) (zero : Bool) : List RawEdge :=
  let pad := padding g inputs
  let a := g.n+pad
  let p := payloadSize zero n
  let hs := helperIds a inputs
  let m := hs.length
  let bits := Nat.clog 2 m
  let ms := ids (a+p) m
  let start := a+p+m
  let r := 3+6*bits
  let second := start+r
  let p' := payloadSize zero (2*m+n)
  let top := second+p'
  g.edges.toList ++ (pathPairs g.n pad).map (fun (u,v) => positiveEdge u v) ++
    (pathPairs a p).map (fun (u,v) => positiveEdge u v) ++
    rectWrite start (innerCrownPairs ms hs (publicIds inputs++ids a p) bits) ++
    (pathPairs second p').map (fun (u,v) => positiveEdge u v) ++ outerEdges start top r

theorem positiveRawEdges_ordered (g : RawLayout) (inputs n : Nat) (zero : Bool) :
    (tailFields g inputs n zero).edges.toList = orderedEdges (positiveRawEdges g inputs n zero) := by
  unfold tailFields positiveRawEdges innerCrownPairs
  simp only [List.length_cons,List.length_range,bitRects_length]
  rw [show 3*(2*Nat.clog 2 (helperIds (g.n+padding g inputs) inputs).length+1) =
      3+6*Nat.clog 2 (helperIds (g.n+padding g inputs) inputs).length by omega]

private theorem pathEdgeWire_exact (a n : Nat) :
    pathEdgeWire a n = numericCNFWire ((pathPairs a n).map
      fun (u,v) => [(positiveEdge u v).1,(positiveEdge u v).2]) := by
  unfold pathEdgeWire
  apply congrArg numericCNFWire
  apply List.map_congr_left
  intro uv h
  obtain ⟨u,v⟩ := uv
  have le : u ≤ v := by
    unfold pathPairs at h
    obtain ⟨j,hj,eq⟩ := List.mem_iff_getElem.mp h
    simp only [List.getElem_zip,List.getElem_tail,ids,List.getElem_map,List.getElem_range] at eq
    obtain ⟨hu,hv⟩ := Prod.mk.inj eq
    omega
  simp [positiveEdge,positiveRow,Nat.min_eq_left le,Nat.max_eq_right le]

set_option maxHeartbeats 2500000 in
/-- Identify the machine's pre-normalization bit word with the same
ordered-by-construction edge records explicitly normalized in tailFields. -/
theorem positiveEdgeWord_exact (w inputs n : Nat) (F : RawCNF) (zero : Bool)
    (g : RawLayout) (hn : g.n = 3*(w+F.length))
    (hE : numericTriangleEdges w F = g.edges.toList.map (fun e => [e.1,e.2]))
    (hi : inputs ≤ w) :
    positiveEdgeWord w inputs n F zero =
      numericCNFWire ((positiveRawEdges g inputs n zero).map (fun e => [e.1,e.2])) := by
  have tri : 3*inputs ≤ g.n+padding g inputs := by omega
  have count : (helperIds (g.n+padding g inputs) inputs).length =
      3*(w+F.length)+padCount (3*(w+F.length)-inputs)-inputs := by
    rw [helperIds_length tri,padding_eq,hn]
  have normalizedCount : (helperIds (3*(w+F.length)+padCount (3*(w+F.length)-inputs)) inputs).length =
    3*(w+F.length)+padCount (3*(w+F.length)-inputs)-inputs := by
    simpa only [padding_eq,hn] using count
  have mapWire (xs ys : List (List (Nat × Bool))) :
      numericCNFWire (xs++ys) = numericCNFWire xs++numericCNFWire ys :=
    List.flatMap_append ..
  unfold positiveEdgeWord positivePrefixEdges positiveRawEdges rectStream outerEdgeWire
  simp only [padding_eq,hn,List.reverse_append,List.reverse_reverse,List.map_append,mapWire,List.append_assoc]
  rw [hE]
  simp only [pathEdgeWire_exact,List.map_map,Function.comp_def,normalizedCount]


#print axioms positiveRawEdges_ordered
#print axioms positiveEdgeWord_exact

end WidthPaper.ReductionComplete.Normalize
