import ScheduleTruthRows
import TailPrimitives

set_option autoImplicit false

namespace WidthPaper.ReductionComplete.Normalize

open ReadTwo FinalHard.Blocks StackWire FinalTail

def payloadStore (n a : Nat) (out : Word) : Store 12 :=
  fun j => if j = 0 then marks n else if j = 3 then marks a
    else if j = 4 then marks (a+1) else if j = 8 then out else []

def positiveRow (a b : Nat) : List (Nat × Bool) := [(a,true),(b,true)]
private def payloadRow : TruthRows := [[(0,true),(1,true)]]

private def payloadStep : Block 12 :=
  (writeTruthRows payloadRow).seq ((changeOne 0 .pop).seq
    ((changeOne 3 (.push true)).seq (changeOne 4 (.push true))))

private theorem payloadStep_runs (n a M : Nat) (out : Word) (fit : a+1 ≤ M) :
    ∃ t ≤ 24*M+32, payloadStep.Run (payloadStore (n+1) a out) t
      (payloadStore n (a+1) ((numericRowWire (positiveRow a (a+1))).reverse++out)) := by
  let q := payloadStore (n+1) a out
  let val := (![a,a+1,0] : Fin 3 → Nat)
  let w := (numericRowWire (positiveRow a (a+1))).reverse++out
  let p := payloadStore (n+1) a w
  let r := payloadStore n a w
  let z := put r 3 (marks (a+1))
  have caps (j : Fin 3) : val j ≤ M := by
    fin_cases j
    · exact (Nat.le_succ a).trans fit
    · exact fit
    · exact Nat.zero_le _
  obtain ⟨u,hu,A⟩ := writeTruthRows_runs payloadRow val q (by intro i; fin_cases i <;> rfl)
    rfl rfl M caps (by decide)
  have F : (writeTruthRows payloadRow).Run q u p := by
    have eq (w : Word) : put q 8 w = payloadStore (n+1) a w := by
      funext j
      fin_cases j <;> rfl
    simpa only [payloadRow,val,numericCNFWire,List.map_cons,List.map_nil,List.flatMap_cons,
      List.flatMap_nil,List.append_nil,positiveRow,show q 8 = out from rfl,eq,w,p] using A
  have B : (changeOne 0 .pop).Run p 2 r := by
    have b := changeOne_run (0 : Bank 12) .pop p
    have e : put p 0 (StackOp.apply .pop (p 0)) = r := by
      funext j
      fin_cases j <;> rfl
    rwa [e] at b
  have C : (changeOne 3 (.push true)).Run r 2 z := changeOne_run ..
  have D : (changeOne 4 (.push true)).Run z 2 (payloadStore n (a+1) w) := by
    have d := changeOne_run (4 : Bank 12) (.push true) z
    have e : put z 4 (StackOp.apply (.push true) (z 4)) = payloadStore n (a+1) w := by
      funext j
      fin_cases j <;> rfl
    rwa [e] at d
  change u ≤ (24*M+25)*1+1 at hu
  exact ⟨u+(2+(2+2)),by omega,Block.seq_run F (Block.seq_run B (Block.seq_run C D))⟩

private def payloadRows : Nat → Nat → Emitter.RawCNF
  | 0, _ => []
  | n+1, a => positiveRow a (a+1)::payloadRows n (a+1)

def payloadPath : Block 12 := Block.loop (nonempty 0) payloadStep

private theorem payloadPath_runs_aux (n a M : Nat) (out : Word) (fit : a+n ≤ M) :
    ∃ t ≤ (24*M+33)*n+1, payloadPath.Run (payloadStore n a out) t
      (payloadStore 0 (a+n) ((numericCNFWire (payloadRows n a)).reverse++out)) := by
  induction n generalizing a out with
  | zero =>
    simpa only [Nat.mul_zero,Nat.zero_add,Nat.add_zero,payloadRows,numericCNFWire,
      List.flatMap_nil,List.reverse_nil,List.nil_append] using
      (show ∃ t ≤ 1, payloadPath.Run (payloadStore 0 a out) t (payloadStore 0 a out)
        from ⟨1,le_rfl,Block.loop_done rfl⟩)
  | succ n ih =>
    obtain ⟨u,hu,A⟩ := payloadStep_runs n a M out (by omega)
    obtain ⟨v,hv,B⟩ := ih (a+1) ((numericRowWire (positiveRow a (a+1))).reverse++out) (by omega)
    have more : nonempty 0 (tops (payloadStore (n+1) a out)) = true := rfl
    have all := Block.loop_step more A B
    rw [show a+1+n = a+(n+1) by omega] at all
    refine ⟨u+v+1,?_,?_⟩
    · rw [Nat.mul_succ]
      omega
    · simpa only [payloadPath,payloadRows,numericCNFWire,List.flatMap_cons,
        List.reverse_append,List.append_assoc] using all

private theorem payloadRows_range (n a : Nat) :
    payloadRows n a = (List.range n).map (fun j => positiveRow (a+j) (a+j+1)) := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    rw [payloadRows,ih,List.range_succ_eq_map,List.map_cons,List.map_map,Nat.add_zero]
    congr 1
    apply congrArg (fun f => (List.range n).map f)
    funext j
    dsimp only [Function.comp_def]
    rw [show a+1+j = a+(j+1) by omega]

theorem payloadRows_exact (n a : Nat) :
    payloadRows n a = (pathPairs a (n+1)).map (fun (j,k) => positiveRow j k) := by
  rw [payloadRows_range]
  have eq : pathPairs a (n+1) = (List.range n).map (fun j => (a+j,a+j+1)) := by
    unfold pathPairs ids
    apply List.ext_getElem
    · simp
    · intro j h h'
      simp only [List.getElem_zip,List.getElem_map,List.getElem_range,List.getElem_tail]
      congr 1
  rw [eq,List.map_map]
  rfl

/-- Emit the path component of either crown from its physical running ID
and its edge count. The same endpoint pairs supply the two-vertex bags. -/
theorem payloadPath_runs (n a M : Nat) (out : Word) (fit : a+n ≤ M) :
    ∃ t ≤ (24*M+33)*n+1, payloadPath.Run (payloadStore n a out) t
      (payloadStore 0 (a+n)
        ((numericCNFWire ((pathPairs a (n+1)).map (fun (j,k) => positiveRow j k))).reverse++out)) := by
  rw [← payloadRows_exact]
  exact payloadPath_runs_aux n a M out fit

#print axioms payloadRows_exact
#print axioms payloadPath_runs

end WidthPaper.ReductionComplete.Normalize

