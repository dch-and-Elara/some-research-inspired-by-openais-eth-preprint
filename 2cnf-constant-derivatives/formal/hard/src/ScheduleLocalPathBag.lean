import ScheduleEventBroadcast

set_option autoImplicit false

namespace WidthPaper.ReductionComplete.Normalize

open FinalHard.Blocks StackWire ReadTwo

def localPathBag (pair : Bool) (a : Nat) : List Nat := if pair then [a,a+1] else [a]

private def writeLocalVertex : Block 12 := copyScalarAt 3 8 7 9 (by decide) (by decide) (by decide)

private theorem writeLocalVertex_runs (a n : Nat) (out : Word) :
    writeLocalVertex.Run (triangleBagFieldStore a n out) (8*a+6)
      (triangleBagFieldStore a n ((scalarRecord (.inr a)).reverse++out)) := by
  let s := triangleBagFieldStore a n out
  have A := copyScalarAt_runs 3 8 7 9 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) s a rfl rfl rfl
  have f : put s 8 ((scalarRecord (.inr a)).reverse++s 8) =
      triangleBagFieldStore a n ((scalarRecord (.inr a)).reverse++out) := by
    funext j
    fin_cases j <;> rfl
  rwa [f] at A

private theorem localBump_runs (a n : Nat) (out : Word) :
    (changeOne (3 : Bank 12) (.push true)).Run (triangleBagFieldStore a n out) 2
      (triangleBagFieldStore (a+1) n out) := by
  let s := triangleBagFieldStore a n out
  have A := changeOne_run (3 : Bank 12) (.push true) s
  have f : put s 3 (StackOp.apply (.push true) (s 3)) = triangleBagFieldStore (a+1) n out := by
    funext j
    fin_cases j <;> rfl
  rwa [f] at A

private theorem localStepBack_runs (a n : Nat) (out : Word) :
    (changeOne (3 : Bank 12) .pop).Run (triangleBagFieldStore (a+1) n out) 2
      (triangleBagFieldStore a n out) := by
  let s := triangleBagFieldStore (a+1) n out
  have A := changeOne_run (3 : Bank 12) .pop s
  have f : put s 3 (StackOp.apply .pop (s 3)) = triangleBagFieldStore a n out := by
    funext j
    fin_cases j <;> rfl
  rwa [f] at A

private theorem localBagSize_runs (a n : Nat) (out : Word) :
    (changeOne (4 : Bank 12) (.push true)).Run (triangleBagFieldStore a n out) 2
      (triangleBagFieldStore a (n+1) out) := by
  let s := triangleBagFieldStore a n out
  have A := changeOne_run (4 : Bank 12) (.push true) s
  have f : put s 4 (StackOp.apply (.push true) (s 4)) = triangleBagFieldStore a (n+1) out := by
    funext j
    fin_cases j <;> rfl
  rwa [f] at A

def writeLocalPathBag (pair : Bool) : Block 12 :=
  writeLocalVertex.seq ((changeOne 4 (.push true)).seq
    (if pair then (changeOne 3 (.push true)).seq
      (writeLocalVertex.seq ((changeOne 3 .pop).seq (changeOne 4 (.push true)))) else Block.skip))

theorem writeLocalPathBag_runs (pair : Bool) (a : Nat) (out : Word) :
    let b := localPathBag pair a
    ∃ t ≤ 16*a+28,
      (writeLocalPathBag pair).Run (triangleBagFieldStore a 0 out) t
        (triangleBagFieldStore a b.length ((vertexRecords b).reverse++out)) := by
  dsimp only
  let x := (scalarRecord (.inr a)).reverse++out
  let y := (scalarRecord (.inr (a+1))).reverse++x
  have A := writeLocalVertex_runs a 0 out
  have B := localBagSize_runs a 0 x
  cases pair
  · refine ⟨8*a+6+(2+1),by omega,?_⟩
    simpa [writeLocalPathBag,localPathBag,vertexRecords,scalarStream,x] using
      (Block.seq_run A (Block.seq_run B (Block.skip_run _)))
  · have C := localBump_runs a 1 x
    have D := writeLocalVertex_runs (a+1) 1 x
    have E := localStepBack_runs a 1 y
    have F := localBagSize_runs a 1 y
    have run := Block.seq_run A (Block.seq_run B (Block.seq_run C (Block.seq_run D (Block.seq_run E F))))
    refine ⟨8*a+6+(2+(2+(8*(a+1)+6+(2+2)))),by omega,?_⟩
    simpa only [writeLocalPathBag,localPathBag,if_true,List.length_cons,List.length_nil,vertexRecords,scalarStream,
      List.map_cons,List.map_nil,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.reverse_append,
      List.append_assoc,x,y] using run

#print axioms writeLocalPathBag_runs

end WidthPaper.ReductionComplete.Normalize

