import DenseBinaryOrder
import StackScans

set_option autoImplicit false

namespace WidthPaper.ReductionComplete.DenseOrder

open ReadTwo FinalHard.Blocks

/-- Unsigned comparison on two MSB-first arrays is performed in finite
control with the caller's other stacks retained.  Prefix pairs are
restored, so the next scan can immediately reuse both keys. -/
abbrev compare : Block 6 where
  states := 9
  entry := 0
  action q v :=
    let regs (a b ra rb flag : StackOp) : Ops 6 := fun j =>
      if j.val = 2 then a else if j.val = 3 then b else if j.val = 4 then ra
      else if j.val = 5 then rb else if j.val = 6 then flag else .keep
    let restore (b : Bool) := some (if b then (6 : Fin 9) else 5,regs .keep .keep .keep .keep .keep)
    if q.val < 3 then
      match v 2,v 3 with
      | none,none => restore (q.val == 1)
      | none,some _ => restore true
      | some _,none => restore false
      | some a,some b =>
        let r : Fin 9 := if q.val != 0 then q else if a == b then 0 else if !a then 1 else 2
        some (r,regs .pop .pop (.push a) (.push b) .keep)
    else if q.val == 5 || q.val == 6 then
      match v 4,v 5 with
      | some a,some b => some (q,regs (.push a) (.push b) .pop .pop .keep)
      | none,none => some (8,regs .keep .keep .keep .keep (.push (q.val == 6)))
      | _,_ => none
    else none

def compareState (base : Store 6) (a b ra rb flag : Word) : Store 6 := fun j =>
  if j.val = 2 then a else if j.val = 3 then b else if j.val = 4 then ra
  else if j.val = 5 then rb else if j.val = 6 then flag else base j

private def ops (a b ra rb flag : StackOp) : Ops 6 := fun j =>
  if j.val = 2 then a else if j.val = 3 then b else if j.val = 4 then ra
  else if j.val = 5 then rb else if j.val = 6 then flag else .keep

private def mode (fix lt : Bool) : Fin 9 := if fix then (if lt then 1 else 2) else 0
private def unwind (lt : Bool) : Fin 9 := if lt then 6 else 5

private theorem step {base : Store 6} {q q' : Fin 9} {a b ra rb flag : Word}
    {A B RA RB F : StackOp} {t : Nat} {out : Store 6}
    (h : compare.action q (tops (compareState base a b ra rb flag)) =
      some (q',ops A B RA RB F))
    (hr : compare.Exec q' (compareState base (A.apply a) (B.apply b)
      (RA.apply ra) (RB.apply rb) (F.apply flag)) t out) :
    compare.Exec q (compareState base a b ra rb flag) (t+1) out := by
  apply Block.Exec.step h
  have e : update (ops A B RA RB F) (compareState base a b ra rb flag) =
      compareState base (A.apply a) (B.apply b) (RA.apply ra) (RB.apply rb) (F.apply flag) := by
    funext j
    fin_cases j <;> rfl
  rwa [e]

private theorem rewind (base : Store 6) (lt : Bool) (a b flag : Word) (rev : List (Bool × Bool)) :
    compare.Exec (unwind lt) (compareState base a b (rev.map Prod.fst) (rev.map Prod.snd) flag)
      (rev.length+2) (compareState base ((rev.map Prod.fst).reverse++a)
        ((rev.map Prod.snd).reverse++b) [] [] (lt::flag)) := by
  induction rev generalizing a b with
  | nil =>
    have go : compare.action (unwind lt) (tops (compareState base a b [] [] flag)) =
        some (8,ops .keep .keep .keep .keep (.push lt)) := by cases lt <;> rfl
    exact step go (.done rfl)
  | cons p ps ih =>
    obtain ⟨x,y⟩ := p
    have go : compare.action (unwind lt)
        (tops (compareState base a b (x::ps.map Prod.fst) (y::ps.map Prod.snd) flag)) =
          some (unwind lt,ops (.push x) (.push y) .pop .pop .keep) := by cases lt <;> rfl
    have hr := step go (ih (x::a) (y::b))
    simpa only [List.map_cons,List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons,
      Nat.add_right_comm] using hr

private theorem compareBoth (base : Store 6) (a b flag : Word)
    (rev : List (Bool × Bool)) (fix lt : Bool) :
    ∃ t ≤ rev.length+2*min a.length b.length+3,
      compare.Exec (mode fix lt) (compareState base a b (rev.map Prod.fst) (rev.map Prod.snd) flag) t
        (compareState base ((rev.map Prod.fst).reverse++a) ((rev.map Prod.snd).reverse++b)
          [] [] (StackIdRange.less (fix,lt) a b::flag)) := by
  induction a generalizing b rev fix lt with
  | nil =>
    cases b with
    | nil =>
      have go : compare.action (mode fix lt)
          (tops (compareState base [] [] (rev.map Prod.fst) (rev.map Prod.snd) flag)) =
            some (unwind (fix && lt),ops .keep .keep .keep .keep .keep) := by
        cases fix <;> cases lt <;> rfl
      exact ⟨rev.length+3,by simp,step go (rewind base (fix && lt) [] [] flag rev)⟩
    | cons y ys =>
      have go : compare.action (mode fix lt)
          (tops (compareState base [] (y::ys) (rev.map Prod.fst) (rev.map Prod.snd) flag)) =
            some (unwind true,ops .keep .keep .keep .keep .keep) := by cases fix <;> cases lt <;> rfl
      exact ⟨rev.length+3,by simp,step go (rewind base true [] (y::ys) flag rev)⟩
  | cons x xs ih =>
    cases b with
    | nil =>
      have go : compare.action (mode fix lt)
          (tops (compareState base (x::xs) [] (rev.map Prod.fst) (rev.map Prod.snd) flag)) =
            some (unwind false,ops .keep .keep .keep .keep .keep) := by cases fix <;> cases lt <;> rfl
      exact ⟨rev.length+3,by simp,step go (rewind base false (x::xs) [] flag rev)⟩
    | cons y ys =>
      let nxt := if fix then (fix,lt) else (x != y,!x)
      have go : compare.action (mode fix lt)
          (tops (compareState base (x::xs) (y::ys) (rev.map Prod.fst) (rev.map Prod.snd) flag)) =
            some (mode nxt.1 nxt.2,ops .pop .pop (.push x) (.push y) .keep) := by
        cases fix
        all_goals cases lt
        all_goals cases x
        all_goals cases y
        all_goals rfl
      obtain ⟨u,hu,hr⟩ := ih ys ((x,y)::rev) nxt.1 nxt.2
      have z : nxt = (nxt.1,nxt.2) := by cases nxt; rfl
      have ht : min (x::xs).length (y::ys).length = min xs.length ys.length+1 := by
        simp only [List.length_cons]
        omega
      refine ⟨u+1,by rw [ht]; simp only [List.length_cons] at hu; omega,?_⟩
      have run := step go hr
      simpa only [List.map_cons,List.reverse_cons,List.append_assoc,List.singleton_append,
        StackIdRange.less,← z,nxt] using run

/-- Embeddable comparator for canonical binary IDs. Only the comparison
flag is added, and both operands and every unrelated bank are restored. -/
theorem compare_runs (base : Store 6) (i j : Nat) (flags : Word) :
    let a := StackHeader.payload i
    let b := StackHeader.payload j
    ∃ t ≤ 2*min a.length b.length+3,
      compare.Run (compareState base a b [] [] flags) t
        (compareState base a b [] [] (decide (i < j)::flags)) := by
  let a := StackHeader.payload i
  let b := StackHeader.payload j
  have correct : StackIdRange.less (false,false) a b = decide (i < j) := by
    rw [StackIdRange.less_correct _ _ (StackCanonical.payload_canonical _) (StackCanonical.payload_canonical _)]
    simp only [StackHeader.payload,toDigits_read]
  obtain ⟨t,ht,hr⟩ := compareBoth base a b flags [] false false
  exact ⟨t,by simpa using ht,by simpa only [correct,List.map_nil,List.reverse_nil,List.nil_append] using hr⟩

#print axioms compare_runs

end WidthPaper.ReductionComplete.DenseOrder

