import ScheduleEndpointRange
import TailBounds

set_option autoImplicit false

namespace WidthPaper.ReductionComplete.Normalize

open FinalHard.Blocks StackWire ReadTwo FinalTail

open private WidthPaper.ReductionComplete.Normalize.endpointWire from ScheduleRectangleEdges

private abbrev endTape := WidthPaper.ReductionComplete.Normalize.endpointWire

def privateHelperIds (a n : Nat) : List Nat :=
  (List.range n).flatMap fun i => [a+3*i,a+3*i+1]

private theorem publicCriterion (v inputs : Nat) :
    v ∈ publicIds inputs ↔ v%3 = 0 ∧ v < 3*inputs := by
  simp only [publicIds,List.mem_map,List.mem_range]
  constructor
  · rintro ⟨i,hi,rfl⟩
    omega
  · rintro ⟨h,k⟩
    exact ⟨v/3,by omega,by omega⟩

private theorem publicPrefixFilter (inputs : Nat) :
    ((List.range (3*inputs)).filter fun v => decide (v%3 ≠ 0)) = privateHelperIds 1 inputs := by
  induction inputs with
  | zero => rfl
  | succ n ih =>
    have count : 3*(n+1) = 3*n+1+1+1 := by omega
    have a : (3*n)%3 = 0 := by omega
    have b : (3*n+1)%3 ≠ 0 := by omega
    have c : (3*n+1+1)%3 ≠ 0 := by omega
    have aa : decide ((3*n)%3 ≠ 0) = false := decide_eq_false (fun h => h a)
    have bb : decide ((3*n+1)%3 ≠ 0) = true := decide_eq_true b
    have cc : decide ((3*n+1+1)%3 ≠ 0) = true := decide_eq_true c
    rw [count,List.range_succ,List.range_succ,List.range_succ]
    simp only [List.filter_append,List.filter_cons,List.filter_nil,aa,bb,cc,
      Bool.false_eq_true,if_false,if_true,List.append_nil,ih]
    conv =>
      rhs
      unfold privateHelperIds
      rw [List.range_succ,List.flatMap_append,List.flatMap_singleton]
    rw [show 1+3*n = 3*n+1 by omega]
    simp only [List.append_assoc,List.singleton_append]
    rfl

/-- Ordered helper ranks consist of two private vertices per public
triangle, followed by every remaining vertex through the padding. -/
theorem helperIds_partition (inputs padded : Nat) (fit : 3*inputs ≤ padded) :
    helperIds padded inputs = privateHelperIds 1 inputs++ids (3*inputs) (padded-3*inputs) := by
  have decomp : List.range padded = List.range (3*inputs) ++ ids (3*inputs) (padded-3*inputs) := by
    simpa only [ids,Nat.add_sub_of_le fit] using
      (List.range_add (n := 3*inputs) (m := padded-3*inputs))
  unfold helperIds
  rw [decomp,List.filter_append]
  have first : ((List.range (3*inputs)).filter fun v => decide (v ∉ publicIds inputs)) =
      ((List.range (3*inputs)).filter fun v => decide (v%3 ≠ 0)) := by
    apply List.filter_congr
    intro v mem
    have b := List.mem_range.mp mem
    simp only [publicCriterion,b,and_true]
  have last : (ids (3*inputs) (padded-3*inputs)).filter (fun v => decide (v ∉ publicIds inputs)) =
      ids (3*inputs) (padded-3*inputs) := by
    apply List.filter_eq_self.mpr
    intro v hv
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hv
    exact decide_eq_true (fun h => by have hh := publicIds_mem h; omega)
  rw [first,publicPrefixFilter,last]

private def pushId : Block 12 := changeOne 3 (.push true)

private theorem pushId_runs (n a : Nat) (out : Word) :
    pushId.Run (endpointRangeStore n a out) 2 (endpointRangeStore n (a+1) out) := by
  have h := changeOne_run (3 : Bank 12) (.push true) (endpointRangeStore n a out)
  have eq : put (endpointRangeStore n a out) 3
      (StackOp.apply (.push true) (endpointRangeStore n a out 3)) = endpointRangeStore n (a+1) out := by
    funext j
    fin_cases j <;> rfl
  rwa [eq] at h

private def privateHelperStep : Block 12 :=
  let putId := writeEndpoint (3 : Bank 12) 8 9
  putId.seq (pushId.seq (putId.seq ((changeOne 0 .pop).seq (pushId.seq pushId))))

private theorem privateHelperStep_runs (n a : Nat) (out : Word) :
    privateHelperStep.Run (endpointRangeStore (n+1) a out) (24*a+32)
      (endpointRangeStore n (a+3) ((endTape [a,a+1]).reverse++out)) := by
  let x := (ordinalField a).reverse++out
  let y := (ordinalField (a+1)).reverse++x
  have write (b : Nat) (w : Word) :
      (writeEndpoint (3 : Bank 12) 8 9).Run (endpointRangeStore (n+1) b w) (12*b+6)
        (endpointRangeStore (n+1) b ((ordinalField b).reverse++w)) := by
    have A := writeEndpoint_runs (3 : Bank 12) 8 9 (by decide) (by decide) (by decide)
      (endpointRangeStore (n+1) b w) b rfl rfl
    have fmt : put (endpointRangeStore (n+1) b w) 8
        ((ordinalField b).reverse++endpointRangeStore (n+1) b w 8) =
        endpointRangeStore (n+1) b ((ordinalField b).reverse++w) := by
      funext j
      fin_cases j <;> rfl
    rwa [fmt] at A
  let z := endpointRangeStore (n+1) (a+1) y
  have drop := changeOne_run (0 : Bank 12) .pop z
  have fmt : put z 0 (StackOp.apply .pop (z 0)) = endpointRangeStore n (a+1) y := by
    funext j
    fin_cases j <;> rfl
  rw [fmt] at drop
  have run := Block.seq_run (write a out) (Block.seq_run (pushId_runs (n+1) a x)
    (Block.seq_run (write (a+1) x) (Block.seq_run drop
      (Block.seq_run (pushId_runs n (a+1) y) (pushId_runs n (a+2) y)))))
  have cost : 12*a+6+(2+(12*(a+1)+6+(2+(2+2)))) = 24*a+32 := by omega
  rw [cost] at run
  simpa only [endTape,WidthPaper.ReductionComplete.Normalize.endpointWire,List.flatMap_cons,
    List.flatMap_nil,List.append_nil,List.reverse_append,List.append_assoc,x,y] using run

def privateHelperBlock : Block 12 := Block.loop (nonempty 0) privateHelperStep

private theorem privateHelperCons (a n : Nat) :
    privateHelperIds a (n+1) = [a,a+1]++privateHelperIds (a+3) n := by
  unfold privateHelperIds
  rw [List.range_succ_eq_map,List.flatMap_cons,List.flatMap_map]
  simp only [Nat.mul_zero,Nat.add_zero]
  congr 1
  apply congrArg (fun f => (List.range n).flatMap f)
  funext i
  change [a+3*(i+1),a+3*(i+1)+1] = [a+3+3*i,a+3+3*i+1]
  rw [show a+3*(i+1) = a+3+3*i by omega]

theorem privateHelperBlock_runs (n a M : Nat) (out : Word) (cap : a+3*n ≤ M) :
    ∃ t ≤ (24*M+33)*n+1,
      privateHelperBlock.Run (endpointRangeStore n a out) t
        (endpointRangeStore 0 (a+3*n) ((endTape (privateHelperIds a n)).reverse++out)) := by
  induction n generalizing a out with
  | zero =>
    have h : nonempty 0 (tops (endpointRangeStore 0 a out)) = false := rfl
    exact ⟨1,by omega,Block.loop_done h⟩
  | succ n ih =>
    obtain ⟨u,hu,B⟩ := ih (a+3) ((endTape [a,a+1]).reverse++out) (by omega)
    have A := privateHelperStep_runs n a out
    have h : nonempty 0 (tops (endpointRangeStore (n+1) a out)) = true := rfl
    have both := Block.loop_step h A B
    rw [show a+3+3*n = a+3*(n+1) by omega] at both
    refine ⟨24*a+32+u+1,?_,?_⟩
    · rw [Nat.mul_succ]
      omega
    · rw [privateHelperCons]
      simpa only [endTape,WidthPaper.ReductionComplete.Normalize.endpointWire,List.flatMap_append,
        List.reverse_append,List.append_assoc] using both

#print axioms helperIds_partition
#print axioms privateHelperBlock_runs

end WidthPaper.ReductionComplete.Normalize
