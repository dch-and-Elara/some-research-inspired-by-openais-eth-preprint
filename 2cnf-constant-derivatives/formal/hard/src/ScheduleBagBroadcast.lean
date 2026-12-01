import ScheduleFieldStream
import TailFields
import StackArithmetic

set_option autoImplicit false

namespace WidthPaper.ReductionComplete.Normalize

open ReadTwo FinalHard.Blocks StackWire FinalTail

def vertexRecords (xs : List Nat) : Word := scalarStream (xs.map Sum.inr)

def broadcastBagStore (b left right : Word) (n guard : Nat) (out : Word) : Store 12 :=
  fun j => if j = 3 then marks n else if j = 4 then marks guard
    else if j = 6 then b else if j = 7 then left else if j = 10 then right else if j = 8 then out else []

private def makeBroadcastHeader : Block 12 :=
  (copyAdd 3 2 9).seq ((copyAdd 4 2 9).seq ((copyAdd 4 2 9).seq
    ((changeOne 8 (.push true)).seq (emitKeyAt 2 8 9 (by decide) (by decide) (by decide)))))

private theorem makeBroadcastHeader_runs (b left right : Word) (n r : Nat) (out : Word) :
    makeBroadcastHeader.Run (broadcastBagStore b left right n r out) (8*n+16*r+10)
      (broadcastBagStore b left right n r ((scalarRecord (.inr (n+2*r))).reverse++out)) := by
  let s := broadcastBagStore b left right n r out
  let a := put s 2 (marks n)
  let f := put a 2 (marks (r+n))
  let m := put f 2 (marks (r+(r+n)))
  let q := put m 8 (true::out)
  have A := copyAdd_run (a := (3 : Bank 12)) (b := 2) (tmp := 9) (by decide) (by decide) (by decide) s n rfl rfl
  have B := copyAdd_run (a := (4 : Bank 12)) (b := 2) (tmp := 9) (by decide) (by decide) (by decide) a r rfl rfl
  have C := copyAdd_run (a := (4 : Bank 12)) (b := 2) (tmp := 9) (by decide) (by decide) (by decide) f r rfl rfl
  rw [show s 2 = [] from rfl,List.append_nil] at A
  rw [show a 2 = marks n from rfl,marks_concat] at B
  rw [show f 2 = marks (r+n) from rfl,marks_concat] at C
  have D : (changeOne 8 (.push true)).Run m 2 q := changeOne_run ..
  have E := emitKeyAt_runs (2 : Bank 12) 8 9 (by decide) (by decide) (by decide) q
  have q2 : q 2 = marks (r+(r+n)) := rfl
  have q8 : q 8 = true::out := rfl
  rw [q2,q8,marks_len] at E
  have eq : r+(r+n) = n+2*r := by omega
  have final : put (put q 2 []) 8 ((StackLookup.field (marks (r+(r+n)))).reverse++true::out) =
      broadcastBagStore b left right n r ((scalarRecord (.inr (n+2*r))).reverse++out) := by
    rw [eq]
    simp only [scalarRecord,ordinalField,List.reverse_cons,List.append_assoc,List.singleton_append]
    funext j
    fin_cases j <;> rfl
  rw [final] at E
  have run := Block.seq_run A (Block.seq_run B (Block.seq_run C (Block.seq_run D E)))
  have t : 6*n+2+(6*r+2+(6*r+2+(2+(2*(r+(r+n))+2)))) = 8*n+16*r+10 := by omega
  rwa [t] at run

private def broadcastChunks (afterInner : Bool) : Block 12 :=
  if afterInner then (copyForward 7 8 9).seq ((copyForward 6 8 9).seq (copyForward 10 8 9))
  else (copyForward 6 8 9).seq ((copyForward 7 8 9).seq (copyForward 10 8 9))

def broadcastBagBlock (afterInner : Bool) : Block 12 :=
  makeBroadcastHeader.seq (broadcastChunks afterInner)

private theorem copyBagChunk (s : Store 12) (j : Bank 12) (h : j ≠ 8) (h' : j ≠ 9)
    (empty : s 9 = []) : (copyForward j 8 9).Run s (6*(s j).length+2) (put s 8 (s j++s 8)) :=
  copyForward_runs j 8 9 h h' (by decide) s empty

/-- Actual guard broadcast for a bag entirely before the inner crown,
or entirely between the inner crown and the outer crown. The caller
supplies the section flag and the physical records. -/
theorem broadcastBagBlock_runs (afterInner : Bool) (bag lhs rhs : List Nat) (out : Word)
    (same : lhs.length = rhs.length) :
    let bs := if afterInner then lhs++bag++rhs else bag++lhs++rhs
    let a := vertexRecords bag
    let l := vertexRecords lhs
    let r := vertexRecords rhs
    (broadcastBagBlock afterInner).Run (broadcastBagStore a.reverse l.reverse r.reverse bag.length lhs.length out)
      (8*bag.length+16*lhs.length+16+6*(a.length+l.length+r.length))
      (broadcastBagStore a.reverse l.reverse r.reverse bag.length lhs.length
        ((scalarRecord (.inr bs.length)++vertexRecords bs).reverse++out)) := by
  dsimp only
  let a := vertexRecords bag
  let l := vertexRecords lhs
  let r := vertexRecords rhs
  let n := bag.length
  let k := lhs.length
  let header := (scalarRecord (.inr (n+2*k))).reverse++out
  let s := broadcastBagStore a.reverse l.reverse r.reverse n k header
  have first := makeBroadcastHeader_runs a.reverse l.reverse r.reverse n k out
  have copy (j : Bank 12) (h : j ≠ 8) (h' : j ≠ 9) (data acc : Word)
      (on : broadcastBagStore a.reverse l.reverse r.reverse n k acc j = data) :
      (copyForward j 8 9).Run (broadcastBagStore a.reverse l.reverse r.reverse n k acc) (6*data.length+2)
        (broadcastBagStore a.reverse l.reverse r.reverse n k (data++acc)) := by
    let q := broadcastBagStore a.reverse l.reverse r.reverse n k acc
    have exec := copyBagChunk q j h h' rfl
    rw [show q j = data from on,show q 8 = acc from rfl] at exec
    have fmt : put q 8 (data++acc) = broadcastBagStore a.reverse l.reverse r.reverse n k (data++acc) := by
      funext v
      fin_cases v <;> rfl
    rwa [fmt] at exec
  have lengths : (lhs++(bag++rhs)).length = n+2*k ∧ (bag++(lhs++rhs)).length = n+2*k := by
    simp only [List.length_append,same,n,k]
    omega
  have stream (u v : List Nat) : vertexRecords (u++v) = vertexRecords u++vertexRecords v := by
    simp only [vertexRecords,scalarStream,List.map_append,List.flatMap_append]
  cases afterInner
  · have steps := Block.seq_run first (Block.seq_run (copy 6 (by decide) (by decide) a.reverse header rfl)
      (Block.seq_run (copy 7 (by decide) (by decide) l.reverse (a.reverse++header) rfl)
        (copy 10 (by decide) (by decide) r.reverse (l.reverse++(a.reverse++header)) rfl)))
    have t : 8*n+16*k+10+(6*a.reverse.length+2+(6*l.reverse.length+2+(6*r.reverse.length+2))) =
        8*n+16*k+16+6*(a.length+l.length+r.length) := by simp only [List.length_reverse]; omega
    rw [t] at steps
    simpa only [broadcastBagBlock,broadcastChunks,if_false,Bool.false_eq_true,lengths.2,stream,a,l,r,n,k,
      List.reverse_append,List.append_assoc,header] using steps
  · have steps := Block.seq_run first (Block.seq_run (copy 7 (by decide) (by decide) l.reverse header rfl)
      (Block.seq_run (copy 6 (by decide) (by decide) a.reverse (l.reverse++header) rfl)
        (copy 10 (by decide) (by decide) r.reverse (a.reverse++(l.reverse++header)) rfl)))
    have t : 8*n+16*k+10+(6*l.reverse.length+2+(6*a.reverse.length+2+(6*r.reverse.length+2))) =
        8*n+16*k+16+6*(a.length+l.length+r.length) := by simp only [List.length_reverse]; omega
    rw [t] at steps
    simpa only [broadcastBagBlock,broadcastChunks,if_true,lengths.1,stream,a,l,r,n,k,
      List.reverse_append,List.append_assoc,header] using steps

#print axioms broadcastBagBlock_runs

end WidthPaper.ReductionComplete.Normalize

