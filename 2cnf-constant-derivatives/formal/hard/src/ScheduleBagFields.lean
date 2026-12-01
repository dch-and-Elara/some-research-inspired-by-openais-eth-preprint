import ScheduleFieldStream
import ScheduleBagBroadcast

set_option autoImplicit false

namespace WidthPaper.ReductionComplete.Normalize

open FinalHard.Blocks ReadTwo StackWire

/-- Append one natural-number field and leave its ordinal register intact. -/
def copyScalarAt (src dst stage scratch : Bank 12)
    (ds : dst ≠ stage) (dt : dst ≠ scratch) (st : stage ≠ scratch) : Block 12 :=
  (changeOne dst (.push true)).seq
    ((copyForward src stage scratch).seq (emitKeyAt stage dst scratch ds.symm st dt))

theorem copyScalarAt_runs (src dst stage scratch : Bank 12)
    (sd : src ≠ dst) (ss : src ≠ stage) (st' : src ≠ scratch)
    (ds : dst ≠ stage) (dt : dst ≠ scratch) (st : stage ≠ scratch)
    (q : Store 12) (n : Nat) (num : q src = marks n) (work : q stage = []) (empty : q scratch = []) :
    (copyScalarAt src dst stage scratch ds dt st).Run q (8*n+6)
      (put q dst ((scalarRecord (.inr n)).reverse++q dst)) := by
  let a := put q dst (true::q dst)
  let b := put a stage (marks n)
  have A : (changeOne dst (.push true)).Run q 2 a := changeOne_run ..
  have B := copyForward_runs src stage scratch ss st' st a
    ((put_other _ dt.symm _).trans empty)
  rw [show a src = marks n from (put_other _ sd _).trans num,
    show a stage = [] from (put_other _ ds.symm _).trans work,List.append_nil,marks_len] at B
  have C := emitKeyAt_runs stage dst scratch ds.symm st dt b
  have form : put (put b stage []) dst ((StackLookup.field (b stage)).reverse++b dst) =
      put q dst ((scalarRecord (.inr n)).reverse++q dst) := by
    rw [show b stage = marks n from put_here ..,
      show b dst = true::q dst from (put_other _ ds _).trans (put_here ..)]
    simp only [scalarRecord,ordinalField,List.reverse_cons,List.append_assoc,List.singleton_append]
    funext j
    by_cases h : j = dst
    · simp [put,h]
    · by_cases e : j = stage
      · rw [e,put_other _ ds.symm,put_here,put_other _ ds.symm,work]
      · simp [b,a,put,h,e]
  rw [form,show (b stage).length = n from (congrArg List.length (put_here a stage (marks n))).trans
    (marks_len n)] at C
  have time : 2+(6*n+2+(2*n+2)) = 8*n+6 := by omega
  exact time ▸ Block.seq_run A (Block.seq_run B C)

def bagRecord (bag : List Nat) : Word :=
  scalarRecord (.inr bag.length)++vertexRecords bag

def bagTable (bags : List (List Nat)) : Word := bags.flatMap bagRecord

private def writePayloadSingleton : Block 12 :=
  (changeOne 2 (.push true)).seq
    ((copyScalarAt 2 8 7 9 (by decide) (by decide) (by decide)).seq
      ((changeOne 2 .pop).seq (copyScalarAt 3 8 7 9 (by decide) (by decide) (by decide))))

private def writePayloadPair : Block 12 :=
  (changeOne 2 (.push true)).seq
    ((changeOne 2 (.push true)).seq
      ((copyScalarAt 2 8 7 9 (by decide) (by decide) (by decide)).seq
       ((changeOne 2 .pop).seq ((changeOne 2 .pop).seq
          ((copyScalarAt 3 8 7 9 (by decide) (by decide) (by decide)).seq
            (copyScalarAt 4 8 7 9 (by decide) (by decide) (by decide)))))))

def payloadBagStore (n a : Nat) (out : Word) : Store 12 :=
  fun j => if j = 0 then marks n else if j = 3 then marks a
    else if j = 4 then marks (a+1) else if j = 8 then out else []

private theorem writePayloadSingleton_runs (n a : Nat) (out : Word) :
    writePayloadSingleton.Run (payloadBagStore n a out) (8*a+24)
      (payloadBagStore n a ((bagRecord [a]).reverse++out)) := by
  let s := payloadBagStore n a out
  let q := put s 2 (marks 1)
  let head := (scalarRecord (.inr 1)).reverse++out
  let p := payloadBagStore n a head
  have A : (changeOne (2 : Bank 12) (.push true)).Run s 2 q := changeOne_run ..
  have B := copyScalarAt_runs 2 8 7 9 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) q 1 rfl rfl rfl
  have C : (changeOne (2 : Bank 12) .pop).Run (put q 8 head) 2 p := by
    have r := changeOne_run (2 : Bank 12) .pop (put q 8 head)
    have fmt : put (put q 8 head) 2 (StackOp.apply .pop (put q 8 head 2)) = p := by
      funext j
      fin_cases j <;> rfl
    rwa [fmt] at r
  have D := copyScalarAt_runs 3 8 7 9 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) p a rfl rfl rfl
  have fmt : put p 8 ((scalarRecord (.inr a)).reverse++p 8) =
      payloadBagStore n a ((bagRecord [a]).reverse++out) := by
    simp only [bagRecord,vertexRecords,scalarStream,List.map_cons,List.map_nil,List.flatMap_cons,
      List.flatMap_nil,List.append_nil,List.reverse_append,List.append_assoc,show p 8 = head from rfl,head]
    funext j
    fin_cases j <;> rfl
  rw [fmt] at D
  have total : 2+((8*1+6)+(2+(8*a+6))) = 8*a+24 := by omega
  exact total ▸ Block.seq_run A (Block.seq_run B (Block.seq_run C D))

private theorem writePayloadPair_runs (n a : Nat) (out : Word) :
    writePayloadPair.Run (payloadBagStore n a out) (16*a+50)
      (payloadBagStore n a ((bagRecord [a,a+1]).reverse++out)) := by
  let s := payloadBagStore n a out
  let q := put s 2 (marks 1)
  let r := put s 2 (marks 2)
  let head := (scalarRecord (.inr 2)).reverse++out
  let p := payloadBagStore n a head
  let aux := put p 2 (marks 1)
  let mid := (scalarRecord (.inr a)).reverse++head
  let m := payloadBagStore n a mid
  have A : (changeOne (2 : Bank 12) (.push true)).Run s 2 q := changeOne_run ..
  have B : (changeOne (2 : Bank 12) (.push true)).Run q 2 r := by
    have step := changeOne_run (2 : Bank 12) (.push true) q
    have eq : put q 2 (StackOp.apply (.push true) (q 2)) = r := by
      change put (put s 2 (marks 1)) 2 (marks 2) = put s 2 (marks 2)
      exact put_again ..
    rwa [eq] at step
  have C := copyScalarAt_runs 2 8 7 9 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) r 2 rfl rfl rfl
  have D : (changeOne (2 : Bank 12) .pop).Run (put r 8 head) 2 aux := by
    have move := changeOne_run (2 : Bank 12) .pop (put r 8 head)
    have fmt : put (put r 8 head) 2 (StackOp.apply .pop (put r 8 head 2)) = aux := by
      funext j
      fin_cases j <;> rfl
    rwa [fmt] at move
  have E : (changeOne (2 : Bank 12) .pop).Run aux 2 p := by
    have f := changeOne_run (2 : Bank 12) .pop aux
    have fmt : put aux 2 (StackOp.apply .pop (aux 2)) = p := by
      funext j
      fin_cases j <;> rfl
    rwa [fmt] at f
  have G := copyScalarAt_runs 3 8 7 9 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) p a rfl rfl rfl
  have before : put p 8 ((scalarRecord (.inr a)).reverse++p 8) = m := by
    funext j
    fin_cases j <;> rfl
  rw [before] at G
  have H := copyScalarAt_runs 4 8 7 9 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) m (a+1) rfl rfl rfl
  have fmt : put m 8 ((scalarRecord (.inr (a+1))).reverse++m 8) =
      payloadBagStore n a ((bagRecord [a,a+1]).reverse++out) := by
    simp only [bagRecord,vertexRecords,scalarStream,List.map_cons,List.map_nil,List.flatMap_cons,
      List.flatMap_nil,List.append_nil,List.reverse_append,List.append_assoc,show m 8 = mid from rfl,mid,head]
    funext j
    fin_cases j <;> rfl
  rw [fmt] at H
  have total : 2+(2+(8*2+6+(2+(2+(8*a+6+(8*(a+1)+6)))))) = 16*a+50 := by omega
  exact total ▸ Block.seq_run A (Block.seq_run B (Block.seq_run C
    (Block.seq_run D (Block.seq_run E (Block.seq_run G H)))))

#print axioms copyScalarAt_runs
#print axioms writePayloadSingleton_runs
#print axioms writePayloadPair_runs

end WidthPaper.ReductionComplete.Normalize

