import ScheduleEdgeTest
import ScheduleBagFields
import SchedulePullPlan

set_option autoImplicit false

namespace WidthPaper.ReductionComplete.Normalize

open FinalHard.Blocks StackWire ReadTwo FinalTail

abbrev lexControl := firstBanks 12 12
abbrev lexProbe := nextBanks 12 12

def edgeLexStore (wire : Word) (inner a b count : Nat) (out : Word) : Store 12 :=
  fun j => if j = 0 then marks inner else if j = 1 then wire else if j = 3 then marks a
    else if j = 4 then marks b else if j = 5 then marks count else if j = 8 then out else []

def positiveClauseScalars (e : EdgeIds) : List Scalar :=
  [.inl true,.inr e.1,.inl true,.inr e.2]

def edgeFields (es : List EdgeIds) : Word :=
  scalarStream (es.flatMap positiveClauseScalars)

private def lexPulls : List (BankPull 12 12 9) :=
  [⟨1,0,by decide⟩,⟨3,4,by decide⟩,⟨4,5,by decide⟩]

def edgeLexLoad : Block 26 := pullPlan (9 : Bank 12) lexPulls

theorem edgeLexLoad_runs (wire : Word) (inner a b count : Nat) (out : Word) :
    let s := edgeLexStore wire inner a b count out
    edgeLexLoad.Run (twoStores s (fun _ : Bank 12 => []))
      (6*(wire.length+a+b)+7) (twoStores s (edgeTestStore wire a b false)) := by
  dsimp only
  let s := edgeLexStore wire inner a b count out
  let q : Store 12 := fun _ => []
  have A := pullPlan_runs (9 : Bank 12) lexPulls s q rfl
  have f : pulledStore lexPulls s q = edgeTestStore wire a b false := by
    unfold pulledStore lexPulls
    simp only [List.foldl_cons,List.foldl_nil,show s 1 = wire from rfl,show s 3 = marks a from rfl,
      show s 4 = marks b from rfl]
    funext j
    fin_cases j <;> first | rfl | exact List.append_nil _
  have h : pullPlanTime lexPulls s = 6*(wire.length+a+b)+7 := by
    simp only [pullPlanTime,lexPulls,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
      show s 1 = wire from rfl,show s 3 = marks a from rfl,show s 4 = marks b from rfl,marks_len]
    omega
  rwa [f,h] at A

private def writeTrueScalar : Block 12 :=
  (changeOne 8 (.push false)).seq (changeOne 8 (.push true))

private theorem writeTrueScalar_runs (s : Store 12) :
    writeTrueScalar.Run s 4 (put s 8 ((scalarRecord (.inl true)).reverse++s 8)) := by
  let q := put s 8 (false::s 8)
  have A : (changeOne (8 : Bank 12) (.push false)).Run s 2 q := changeOne_run ..
  have B := changeOne_run (8 : Bank 12) (.push true) q
  simp only [q,put_here,StackOp.apply,put_again]
    at B
  exact Block.seq_run A B

def writeEdgeScalars : Block 12 :=
  writeTrueScalar.seq ((copyScalarAt 3 8 7 9 (by decide) (by decide) (by decide)).seq
    (writeTrueScalar.seq ((copyScalarAt 4 8 7 9 (by decide) (by decide) (by decide)).seq
      (changeOne 5 (.push true)))))

theorem writeEdgeScalars_runs (wire : Word) (inner a b count : Nat) (out : Word) :
    writeEdgeScalars.Run (edgeLexStore wire inner a b count out) (8*a+8*b+22)
      (edgeLexStore wire inner a b (count+1) ((edgeFields [(a,b)]).reverse++out)) := by
  let s := edgeLexStore wire inner a b count out
  let t := put s 8 ((scalarRecord (.inl true)).reverse++out)
  let p := put t 8 ((scalarRecord (.inr a)).reverse++t 8)
  let q := put p 8 ((scalarRecord (.inl true)).reverse++p 8)
  let r := put q 8 ((scalarRecord (.inr b)).reverse++q 8)
  have A : writeTrueScalar.Run s 4 t := writeTrueScalar_runs s
  have B := copyScalarAt_runs 3 8 7 9 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) t a rfl rfl rfl
  have C : writeTrueScalar.Run p 4 q := writeTrueScalar_runs p
  have D := copyScalarAt_runs 4 8 7 9 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) q b rfl rfl rfl
  have E := changeOne_run (5 : Bank 12) (.push true) r
  have f : put r 5 (StackOp.apply (.push true) (r 5)) =
      edgeLexStore wire inner a b (count+1) ((edgeFields [(a,b)]).reverse++out) := by
    have h : r 8 = ((edgeFields [(a,b)]).reverse++out) := by
      simp only [r,q,p,t,put_here,edgeFields,positiveClauseScalars,scalarStream,List.flatMap_cons,
        List.flatMap_nil,List.append_nil,List.reverse_append,List.append_assoc]
    funext j
    fin_cases j <;> first | rfl | exact h
  rw [f] at E
  rw [show 8*a+8*b+22 = 4+(8*a+6+(4+(8*b+6+2))) by omega]
  exact Block.seq_run A (Block.seq_run B (Block.seq_run C (Block.seq_run D E)))

def stepLexRight : Block 12 :=
  (changeOne 0 .pop).seq (changeOne 4 (.push true))

theorem stepLexRight_runs (wire : Word) (n a b count : Nat) (out : Word) :
    stepLexRight.Run (edgeLexStore wire (n+1) a b count out) 4
      (edgeLexStore wire n a (b+1) count out) := by
  let s := edgeLexStore wire (n+1) a b count out
  let p := edgeLexStore wire n a b count out
  have A := changeOne_run (0 : Bank 12) .pop s
  have B := changeOne_run (4 : Bank 12) (.push true) p
  have f : put s 0 (StackOp.apply .pop (s 0)) = p := by funext k; fin_cases k <;> rfl
  have g : put p 4 (StackOp.apply (.push true) (p 4)) = edgeLexStore wire n a (b+1) count out := by
    funext k
    fin_cases k <;> rfl
  rw [f] at A
  rw [g] at B
  exact Block.seq_run A B

#print axioms edgeLexLoad_runs
#print axioms writeEdgeScalars_runs
#print axioms stepLexRight_runs

end WidthPaper.ReductionComplete.Normalize
