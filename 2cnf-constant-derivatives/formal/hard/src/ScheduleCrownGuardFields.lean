import ScheduleBagFields
import TailEdges
import AddressPolyBound

set_option autoImplicit false

namespace WidthPaper.ReductionComplete.Normalize

open FinalHard.Blocks StackWire ReadTwo FinalTail

def guardFieldStore (left vertex : Nat) (out : Word) : Store 12 :=
  fun j => if j = 0 then marks left else if j = 3 then marks vertex else if j = 8 then out else []

private def guardFieldStep : Block 12 :=
  (copyScalarAt 3 8 7 9 (by decide) (by decide) (by decide)).seq
    ((changeOne 0 .pop).seq (changeOne 3 (.push true)))

def guardFieldLoop : Block 12 := Block.loop (nonempty 0) guardFieldStep

private theorem guardFieldStep_runs (left a : Nat) (out : Word) :
    guardFieldStep.Run (guardFieldStore (left+1) a out) (8*a+10)
      (guardFieldStore left (a+1) ((scalarRecord (.inr a)).reverse++out)) := by
  let w := (scalarRecord (.inr a)).reverse++out
  let q := guardFieldStore (left+1) a out
  let z := guardFieldStore (left+1) a w
  let p := guardFieldStore left a w
  have A := copyScalarAt_runs 3 8 7 9 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) q a rfl rfl rfl
  have h : put q 8 ((scalarRecord (.inr a)).reverse++q 8) = z := by
    funext j
    fin_cases j <;> rfl
  rw [h] at A
  have B := changeOne_run (0 : Bank 12) .pop z
  have b : put z 0 (StackOp.apply .pop (z 0)) = p := by
    funext j
    fin_cases j <;> rfl
  rw [b] at B
  have C := changeOne_run (3 : Bank 12) (.push true) p
  have c : put p 3 (StackOp.apply (.push true) (p 3)) = guardFieldStore left (a+1) w := by
    funext j
    fin_cases j <;> rfl
  rw [c] at C
  rw [show 8*a+10 = 8*a+6+(2+2) by omega]
  exact Block.seq_run A (Block.seq_run B C)

private theorem ids_next (a n : Nat) : ids a (n+1) = a::ids (a+1) n := by
  simp only [ids,List.range_succ_eq_map,List.map_cons,List.map_map,Nat.add_zero]
  congr 1
  apply List.map_congr_left
  intro i _
  change a+(i+1) = a+1+i
  omega

theorem guardFieldLoop_runs (left a M : Nat) (out : Word) (fit : a+left ≤ M) :
    ∃ t ≤ (8*M+11)*left+1,
      guardFieldLoop.Run (guardFieldStore left a out) t
        (guardFieldStore 0 (a+left) ((vertexRecords (ids a left)).reverse++out)) := by
  induction left generalizing a out with
  | zero =>
    have off : nonempty 0 (tops (guardFieldStore 0 a out)) = false := rfl
    simp only [Nat.mul_zero,Nat.zero_add,Nat.add_zero,show ids a 0 = [] from rfl,
      show vertexRecords [] = [] from rfl,List.reverse_nil,List.nil_append]
    exact ⟨1,le_rfl,Block.loop_done off⟩
  | succ left ih =>
    let first :=  (scalarRecord (.inr a)).reverse
    obtain ⟨v,hv,B⟩ := ih (a+1) (first++out) (by omega)
    have on : nonempty 0 (tops (guardFieldStore (left+1) a out)) = true := rfl
    have run := Block.loop_step on (guardFieldStep_runs left a out) B
    rw [show a+1+left = a+(left+1) by omega] at run
    refine ⟨8*a+10+v+1,?_,?_⟩
    · rw [Nat.mul_succ]
      omega
    · rw [ids_next]
      simpa only [guardFieldLoop,vertexRecords,scalarStream,List.map_cons,List.flatMap_cons,
        List.reverse_append,List.append_assoc,first] using run

#print axioms guardFieldLoop_runs

end WidthPaper.ReductionComplete.Normalize

