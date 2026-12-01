import ScheduleBagFields
import ScheduleTriangleIDs
import StackArithmetic

set_option autoImplicit false

namespace WidthPaper.ReductionComplete.Normalize

open FinalHard.Blocks StackWire ReadTwo

def triangleBagFieldStore (ordinal n : Nat) (out : Word) : Store 12 :=
  fun j => if j = 3 then marks ordinal else if j = 4 then marks n
    else if j = 8 then out else []

private def bagSite : Block 12 := copyScalarAt 3 8 7 9 (by decide) (by decide) (by decide)

private theorem bagSite_runs (j n : Nat) (out : Word) :
    bagSite.Run (triangleBagFieldStore j n out) (8*j+6)
      (triangleBagFieldStore j n ((scalarRecord (.inr j)).reverse++out)) := by
  let s := triangleBagFieldStore j n out
  have h := copyScalarAt_runs 3 8 7 9 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) s j rfl rfl rfl
  have e : put s 8 ((scalarRecord (.inr j)).reverse++s 8) =
      triangleBagFieldStore j n ((scalarRecord (.inr j)).reverse++out) := by
    funext k
    fin_cases k <;> rfl
  rwa [e] at h

private theorem advanceBagSite_runs (i n : Nat) (out : Word) :
    (changeOne (3 : Bank 12) (.push true)).Run (triangleBagFieldStore i n out) 2
      (triangleBagFieldStore (i+1) n out) := by
  have a := changeOne_run (3 : Bank 12) (.push true) (triangleBagFieldStore i n out)
  have e : put (triangleBagFieldStore i n out) 3
      (StackOp.apply (.push true) (triangleBagFieldStore i n out 3)) =
        triangleBagFieldStore (i+1) n out := by
    funext j
    fin_cases j <;> rfl
  rwa [e] at a

def emitBagTriangle : Block 12 :=
  tripleOrdinal.seq (bagSite.seq ((changeOne 3 (.push true)).seq
    (bagSite.seq ((changeOne 3 (.push true)).seq
      (bagSite.seq ((clear 3).seq (pushMarks 4 3)))))))

/-- Write the three physical vertex records of a selected triangle and
increase the actual count for the enclosing bag's length header. -/
theorem emitBagTriangle_runs (i n : Nat) (out : Word) :
    emitBagTriangle.Run (triangleBagFieldStore i n out) (93*i+64)
      (triangleBagFieldStore 0 (n+3) ((vertexRecords [3*i,3*i+1,3*i+2]).reverse++out)) := by
  let a := 3*i
  let x := (scalarRecord (.inr a)).reverse++out
  let y := (scalarRecord (.inr (a+1))).reverse++x
  let z := (scalarRecord (.inr (a+2))).reverse++y
  let s := triangleBagFieldStore i n out
  let q := triangleBagFieldStore (a+2) n z
  let cleaned := triangleBagFieldStore 0 n z
  have A := tripleOrdinal_runs s i rfl rfl rfl rfl
  have fmt : put s 3 (marks a) = triangleBagFieldStore a n out := by
    funext j
    fin_cases j <;> rfl
  rw [fmt] at A
  have B := bagSite_runs a n out
  have C := advanceBagSite_runs a n x
  have D := bagSite_runs (a+1) n x
  have E := advanceBagSite_runs (a+1) n y
  have F := bagSite_runs (a+2) n y
  have G := clear_run (3 : Bank 12) q
  have clean : put q 3 [] = cleaned := by
    funext j
    fin_cases j <;> rfl
  rw [clean,show q 3 = marks (a+2) from rfl,marks_len] at G
  have H := pushMarks_run (4 : Bank 12) 3 cleaned
  have last : put cleaned 4 (marks 3++cleaned 4) =
      triangleBagFieldStore 0 (n+3) ((vertexRecords [3*i,3*i+1,3*i+2]).reverse++out) := by
    rw [show cleaned 4 = marks n from rfl,marks_concat,Nat.add_comm 3 n]
    simp only [vertexRecords,scalarStream,List.map_cons,List.map_nil,List.flatMap_cons,
      List.flatMap_nil,List.append_nil,List.reverse_append,List.append_assoc]
    funext j
    fin_cases j <;> rfl
  rw [last] at H
  have time : 12*i+4+(8*a+6+(2+(8*(a+1)+6+(2+(8*(a+2)+6+(3*(a+2)+1+(2*3+1))))))) =
      93*i+64 := by dsimp only [a]; omega
  exact time ▸ Block.seq_run A (Block.seq_run B (Block.seq_run C (Block.seq_run D
    (Block.seq_run E (Block.seq_run F (Block.seq_run G H))))))

#print axioms emitBagTriangle_runs

end WidthPaper.ReductionComplete.Normalize

