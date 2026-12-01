import ScheduleHelperEndpoints
import SchedulePullBank
import StackArithmetic

set_option autoImplicit false

namespace WidthPaper.ReductionComplete.Normalize

open FinalHard.Blocks StackWire ReadTwo FinalTail

open private WidthPaper.ReductionComplete.Normalize.endpointWire from ScheduleRectangleEdges

private abbrev tape := WidthPaper.ReductionComplete.Normalize.endpointWire

private def helperPrivate : Block 12 :=
  (changeOne 3 (.push true)).seq (privateHelperBlock.seq (changeOne 3 .pop))

private def helperRest : Block 12 :=
  (copyAdd 3 2 9).seq ((subtract 0 2).seq (endpointRange false))

def helperEndpointsAfter {d : Nat} (inputs padded : Bank d) : Block (d+14) :=
  (pullBank inputs (0 : Bank 12) 9).seq
    ((liftBlock (nextBanks d 12) helperPrivate).seq
      ((pullBank padded (0 : Bank 12) 9).seq (liftBlock (nextBanks d 12) helperRest)))

private theorem helperPrivate_runs (m M : Nat) (fit : 3*m ≤ M) :
    ∃ t ≤ (24*(M+1)+33)*m+5,
      helperPrivate.Run (endpointRangeStore m 0 []) t
        (endpointRangeStore 0 (3*m) (tape (privateHelperIds 1 m)).reverse) := by
  let p := (tape (privateHelperIds 1 m)).reverse
  have A := changeOne_run (3 : Bank 12) (.push true) (endpointRangeStore m 0 [])
  have seed : put (endpointRangeStore m 0 []) 3
      (StackOp.apply (.push true) (endpointRangeStore m 0 [] 3)) = endpointRangeStore m 1 [] := by
    funext j
    fin_cases j <;> rfl
  rw [seed] at A
  obtain ⟨u,hu,B⟩ := privateHelperBlock_runs m 1 (M+1) [] (by omega)
  rw [List.append_nil,show 1+3*m = 3*m+1 by omega] at B
  let s := endpointRangeStore 0 (3*m+1) p
  have C := changeOne_run (3 : Bank 12) .pop s
  have finish : put s 3 (StackOp.apply .pop (s 3)) = endpointRangeStore 0 (3*m) p := by
    funext j
    fin_cases j <;> rfl
  rw [finish] at C
  exact ⟨_,by omega,Block.seq_run A (Block.seq_run B C)⟩

private theorem helperRest_runs (p a M : Nat) (out : Word) (lo : a ≤ p) (hi : p ≤ M) :
    ∃ t ≤ 9*M+3+((12*M+15)*M+1),
      helperRest.Run (endpointRangeStore p a out) t
        (endpointRangeStore 0 p ((tape (ids a (p-a))).reverse++out)) := by
  let q := endpointRangeStore p a out
  let z := put q 2 (marks a)
  have A := copyAdd_run (a := (3 : Bank 12)) (b := 2) (tmp := 9)
    (by decide) (by decide) (by decide) q a rfl rfl
  rw [show q 2 = [] from rfl,List.append_nil] at A
  have B := subtract_run (a := (0 : Bank 12)) (b := 2) (by decide) z p a rfl rfl
  have fmt : put (put z 0 (marks (p-a))) 2 [] = endpointRangeStore (p-a) a out := by
    funext j
    fin_cases j <;> rfl
  rw [fmt] at B
  obtain ⟨u,hu,C⟩ := endpointConsecutive_runs (p-a) a M out (by omega)
  rw [show a+(p-a) = p by omega] at C
  have tcap := Nat.mul_le_mul_left (12*M+15) (show p-a ≤ M by omega)
  exact ⟨_,by omega,Block.seq_run A (Block.seq_run B C)⟩

/-- Materialize the ordered helper IDs directly from the physical public
input count and padded vertex count, including the padding suffix. -/
theorem helperEndpointsAfter_runs {d : Nat} (s : Store d) (inputs padded : Bank d)
    (m p M : Nat) (hm : s inputs = marks m) (hp : s padded = marks p)
    (lower : 3*m ≤ p) (upper : p ≤ M) :
    ∃ t ≤ (24*(M+1)+33)*M+((12*M+15)*M+1)+21*M+12,
      (helperEndpointsAfter inputs padded).Run (twoStores s (fun _ : Bank 12 => [])) t
        (twoStores s (endpointRangeStore 0 p (tape (helperIds p m)).reverse)) := by
  let z : Store 12 := fun _ => []
  let out := (tape (privateHelperIds 1 m)).reverse
  have A := pullBank_runs inputs (0 : Bank 12) 9 (by decide) s z rfl
  have seed : put z 0 (marks m) = endpointRangeStore m 0 [] := by
    funext j
    fin_cases j <;> rfl
  simp only [hm,show z 0 = [] from rfl,List.append_nil,marks_len,seed] at A
  obtain ⟨u,hu,B⟩ := helperPrivate_runs m M (by omega)
  have C := pullBank_runs padded (0 : Bank 12) 9 (by decide) s (endpointRangeStore 0 (3*m) out) rfl
  have fmt : put (endpointRangeStore 0 (3*m) out) 0 (marks p) = endpointRangeStore p (3*m) out := by
    funext j
    fin_cases j <;> rfl
  simp only [hp,show endpointRangeStore 0 (3*m) out 0 = [] from rfl,List.append_nil,marks_len,fmt] at C
  obtain ⟨v,hv,D⟩ := helperRest_runs p (3*m) M out lower upper
  have exact : (tape (ids (3*m) (p-3*m))).reverse++out = (tape (helperIds p m)).reverse := by
    rw [helperIds_partition m p lower]
    simp only [out,WidthPaper.ReductionComplete.Normalize.endpointWire,List.flatMap_append,List.reverse_append]
  rw [exact] at D
  have h := Nat.mul_le_mul_left (24*(M+1)+33) (show m ≤ M by omega)
  exact ⟨_,by omega,Block.seq_run A (Block.seq_run (lift_next_run s B)
    (Block.seq_run C (lift_next_run s D)))⟩

#print axioms helperEndpointsAfter_runs

end WidthPaper.ReductionComplete.Normalize
