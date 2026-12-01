import ScheduleSignedRings

set_option autoImplicit false

namespace WidthPaper.ReductionComplete.Normalize

open CopyParity.CNF

private theorem allRingRows_range (B k first : Nat) :
    allRingRows B k first =
      (List.range k).flatMap (fun i => signedRingRows B (first+i*B) (first+i*B)) := by
  induction k generalizing first with
  | zero => rfl
  | succ k ih =>
    rw [allRingRows,ih,List.range_succ_eq_map,List.flatMap_cons,List.flatMap_map,Nat.zero_mul,Nat.add_zero]
    congr 1
    apply congrArg (fun f => (List.range k).flatMap f)
    funext i
    change signedRingRows B (first+B+i*B) (first+B+i*B) =
      signedRingRows B (first+(i+1)*B) (first+(i+1)*B)
    rw [Nat.succ_mul]
    have h : first+B+i*B = first+(i*B+B) := by omega
    rw [h]

theorem allRingRows_exact (N L : Nat) :
    let f := SignedLift.numbering N L
    allRingRows (L+1) N 0 =
      ((List.finRange N).flatMap (groupCycle (L:=L))).map fun e =>
        [((f e.1.1).val,e.1.2),((f e.2.1).val,e.2.2)] := by
  dsimp only
  rw [allRingRows_range,List.map_flatMap,← List.map_coe_finRange,List.flatMap_map]
  apply congrArg (fun f => (List.finRange N).flatMap f)
  funext i
  simpa only [Function.comp_def,Nat.zero_add] using signedRingRows_exact L i

#print axioms allRingRows_exact

end WidthPaper.ReductionComplete.Normalize

