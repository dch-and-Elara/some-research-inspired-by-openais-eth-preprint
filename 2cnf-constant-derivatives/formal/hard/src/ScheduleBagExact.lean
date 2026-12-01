import ScheduleBagIntervals
import TailDecode

set_option autoImplicit false

namespace WidthPaper.ReductionComplete.Normalize

open Emitter

def triangleBagBlocks (w t : Nat) (F : RawCNF) : List Nat :=
  (List.range (w+F.length)).filter fun i =>
    if i < w then wireBagTest F i t else i-w == t

def numericTriangleBag (w t : Nat) (F : RawCNF) : List Nat :=
  (triangleBagBlocks w t F).flatMap (fun i => [3*i,3*i+1,3*i+2])

def numericTriangleBags (w : Nat) (F : RawCNF) : List (List Nat) :=
  (List.range (F.length+w)).map fun t => numericTriangleBag w t F

open private WidthPaper.Emitter.block WidthPaper.Emitter.fallback WidthPaper.Emitter.clauseTime
  from TriangleLayout in
private theorem blockTest {w : Nat} (F : WireCNF w) (i : Fin (w+F.length)) (t : Fin (F.length+w)) :
    (if i.val < w then wireBagTest (F.map (List.map rawLiteral)) i.val t.val
      else i.val-w == t.val) = decide ((blockSpan F i).Contains t) := by
  by_cases h : i.val < w
  · rw [if_pos h]
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_eq]
    simpa only [blockSpan,h,dif_pos] using wireBagTest_exact F ⟨i.val,h⟩ t
  · rw [if_neg h]
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_eq,beq_iff_eq]
    simp only [blockSpan,h,ClosedSpan.Contains]
    change i.val-w = t.val ↔ i.val-w ≤ t.val ∧ t.val ≤ i.val-w
    omega

private theorem triples_range (k : Nat) :
    ((List.range k).flatMap (fun i => [3*i,3*i+1,3*i+2])) = List.range (3*k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.range_succ,List.flatMap_append,ih]
    have step : 3*(k+1) = 3*k+3 := by omega
    rw [step,List.range_succ,List.range_succ,List.range_succ]
    simp only [List.flatMap_singleton,List.append_assoc,List.singleton_append]
    rfl

open private WidthPaper.Emitter.block from TriangleLayout in
theorem numericTriangleBag_exact {w : Nat} (F : WireCNF w) (t : Fin (F.length+w)) :
    numericTriangleBag w t.val (F.map (List.map rawLiteral)) =
      (intervalBag (fun v => blockSpan F (WidthPaper.Emitter.block v)) t).map Fin.val := by
  let rows := F.map (List.map rawLiteral)
  let keep (i : Nat) : Bool :=
    if i < w then wireBagTest rows i t.val else i-w == t.val
  let h (v : Fin (3*(w+F.length))) := decide ((blockSpan F (WidthPaper.Emitter.block v)).Contains t)
  have numbered : ((List.finRange (3*(w+F.length))).filter h).map Fin.val =
      (List.range (3*(w+F.length))).filter (fun v => keep (v/3)) := by
    rw [← List.map_coe_finRange,List.filter_map]
    apply congrArg (List.map Fin.val)
    apply List.filter_congr
    intro v _
    exact (blockTest F (WidthPaper.Emitter.block v) t).symm
  change ((List.range (w+rows.length)).filter keep).flatMap
      (fun i => [3*i,3*i+1,3*i+2]) = _
  rw [show rows.length = F.length from List.length_map _]
  change _ = ((List.finRange (3*(w+F.length))).filter h).map Fin.val
  rw [numbered,← triples_range,List.filter_flatMap]
  induction (List.range (w+F.length)) with
  | nil => rfl
  | cons i ls ih =>
    have b : (3*i+1)/3 = i := by omega
    have c : (3*i+2)/3 = i := by omega
    cases hv : keep i <;> simp [List.filter_cons,b,c,hv,ih]

theorem numericTriangleBags_exact {w : Nat} (F : WireCNF w) :
    numericTriangleBags w (F.map (List.map rawLiteral)) =
      (triangleInstance F 0).bags.map (List.map Fin.val) := by
  unfold numericTriangleBags
  rw [List.length_map,← List.map_coe_finRange,List.map_map]
  change (List.finRange (F.length+w)).map _ =
    (List.ofFn (fun t => intervalBag (fun v => blockSpan F _) t)).map (List.map Fin.val)
  rw [List.ofFn_eq_map,List.map_map]
  apply List.map_congr_left
  intro t _
  exact numericTriangleBag_exact F t

#print axioms numericTriangleBag_exact
#print axioms numericTriangleBags_exact

end WidthPaper.ReductionComplete.Normalize

