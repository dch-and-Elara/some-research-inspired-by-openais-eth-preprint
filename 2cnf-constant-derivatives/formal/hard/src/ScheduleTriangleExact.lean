import ScheduleCrossRows
import TriangleLayout
import TailDecode
import FlatNumericRows

set_option autoImplicit false

namespace WidthPaper.ReductionComplete.Normalize

open FinalTail

def numericTriangleEdges (w : Nat) (rs : Emitter.RawCNF) : Emitter.RawCNF :=
  numericTriangles (w+rs.length) 0 ++ numericCrossRows rs (3*w)

private theorem numericTriangles_mapRange (k n : Nat) :
    numericTriangles k n = (List.range k).flatMap (fun j => numericTriangle (n+j)) := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    rw [numericTriangles,ih,List.range_succ_eq_map,List.flatMap_cons,List.flatMap_map]
    simp only [Nat.add_zero]
    congr 1
    apply congrArg (fun f => (List.range k).flatMap f)
    funext i
    dsimp only [Function.comp_def]
    rw [show n+1+i = n+(i+1) by omega]

private theorem numericCrossRows_atIndices (F : Emitter.RawCNF) (w : Nat) :
    numericCrossRows F (3*w) = (List.finRange F.length).flatMap
      (fun j => (F.get j).map (numericCross (3*(w+j.val)))) := by
  induction F generalizing w with
  | nil => rfl
  | cons ls F ih =>
    rw [numericCrossRows,show 3*w+3 = 3*(w+1) by omega,ih]
    change _ = (List.finRange (F.length+1)).flatMap
      (fun j => ((ls::F).get j).map (numericCross (3*(w+j.val))))
    rw [List.finRange_succ,List.flatMap_cons,List.flatMap_map]
    congr 1
    apply congrArg (fun f => (List.finRange F.length).flatMap f)
    funext j
    change (F.get j).map (numericCross (3*(w+1+j.val))) =
      (F.get j).map (numericCross (3*(w+(j.val+1))))
    rw [show w+1+j.val = w+(j.val+1) by omega]

open private WidthPaper.FinalEmitter.flatMap_finRange_congr from FlatNumericRows in
open private WidthPaper.Emitter.triangle WidthPaper.Emitter.cross WidthPaper.Emitter.pair
  WidthPaper.Emitter.site WidthPaper.Emitter.wireBlock WidthPaper.Emitter.clauseBlock from TriangleLayout in
theorem numericTriangleEdges_exact {w : Nat} (F : Emitter.WireCNF w) :
    numericTriangleEdges w (F.map (List.map Emitter.rawLiteral)) =
      (Emitter.triangleClauses F).map fun e => [rawPair e |>.1,rawPair e |>.2] := by
  unfold numericTriangleEdges Emitter.triangleClauses
  rw [List.map_append,List.map_flatMap,List.map_flatMap,numericTriangles_mapRange,numericCrossRows_atIndices]
  simp only [List.length_map,Nat.zero_add,← List.map_coe_finRange,List.flatMap_map]
  congr 1
  apply WidthPaper.FinalEmitter.flatMap_finRange_congr (List.length_map _)
  intro i j same
  unfold WidthPaper.Emitter.cross
  simp only [List.get_eq_getElem,List.getElem_map,List.map_map,Function.comp_def,same]
  apply congrArg (fun f => (F[j.val]).map f)
  funext l
  cases h : l.sign <;>
    simp [numericCross,Emitter.rawLiteral,rawPair,WidthPaper.Emitter.pair,
      WidthPaper.Emitter.site,WidthPaper.Emitter.wireBlock,WidthPaper.Emitter.clauseBlock,h]

#print axioms numericTriangleEdges_exact

end WidthPaper.ReductionComplete.Normalize

