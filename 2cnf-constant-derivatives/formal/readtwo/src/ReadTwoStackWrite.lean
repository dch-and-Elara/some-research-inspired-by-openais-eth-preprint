import ReadTwoStackLookup

namespace WidthPaper.ReadTwo.StackWrite

private def regs (i o t : Word) : Fin 3 → Word := ![i,o,t]
private def ops (i o t : StackOp) : Fin 3 → StackOp := ![i,o,t]

/-- Move a suffix in front of a framed old record stream. The two
consecutive reversals are performed on actual stacks. -/
def machine : Machine where
  work := 1
  states := 6
  start := 0
  action q top :=
    let fail := some (5,ops .keep (.push false) .keep)
    match q.val with
    | 0 =>
      match top 0 with
      | none => fail
      | some false => some (2,ops .pop .keep .keep)
      | some true => some (1,ops .pop .keep .keep)
    | 1 =>
      match top 0 with
      | none => fail
      | some b => some (0,ops .pop .keep (.push b))
    | 2 =>
      match top 2 with
      | none => some (3,ops .keep .keep .keep)
      | some b => some (2,ops .keep (.push b) .pop)
    | 3 =>
      match top 0 with
      | none => some (4,ops .keep .keep .keep)
      | some b => some (3,ops .pop .keep (.push b))
    | 4 =>
      match top 2 with
      | none => some (5,ops .keep .keep .keep)
      | some b => some (4,ops .keep (.push b) .pop)
    | _ => none

private def frame (q : Fin 6) (i o t : Word) : Frame machine := ⟨q,regs i o t⟩

private theorem step {q q' : Fin 6} {i o t : Word} {a b c : StackOp} {n : Nat}
    {out : Word} (h : machine.action q (fun j => (regs i o t j).head?) = some (q',ops a b c))
    (later : machine.Runs (frame q' (a.apply i) (b.apply o) (c.apply t)) n out) :
    machine.Runs (frame q i o t) (n+1) out := by
  refine Machine.Runs.next h ?_
  have eq : (fun j => (ops a b c j).apply (regs i o t j)) =
      regs (a.apply i) (b.apply o) (c.apply t) := by
    funext j
    fin_cases j <;> rfl
  exact (congrArg (fun stk : Fin 3 → Word => (⟨q',stk⟩ : Frame machine)) eq).symm ▸ later

private theorem finish (acc out : Word) :
    machine.Runs (frame 4 [] out acc) (acc.length+2) (acc.reverse ++ out) := by
  induction acc generalizing out with
  | nil =>
    exact step (q := 4) (q' := 5) (i := []) (o := out) (t := [])
      (a := .keep) (b := .keep) (c := .keep) rfl (.halt rfl)
  | cons x xs ih =>
    have h := step (q := 4) (q' := 4) (i := []) (o := out) (t := x::xs)
      (a := .keep) (b := .push x) (c := .pop) rfl (ih (x::out))
    simpa [List.reverse_cons,List.append_assoc,Nat.add_assoc] using h

private theorem copyTail (tail out acc : Word) :
    machine.Runs (frame 3 tail out acc) (2*tail.length+acc.length+3)
      (acc.reverse ++ tail ++ out) := by
  induction tail generalizing acc with
  | nil =>
    have h := step (q := 3) (q' := 4) (i := []) (o := out) (t := acc)
      (a := .keep) (b := .keep) (c := .keep) rfl (finish acc out)
    simpa using h
  | cons x xs ih =>
    have h := step (q := 3) (q' := 3) (i := x::xs) (o := out) (t := acc)
      (a := .pop) (b := .keep) (c := .push x) rfl (ih (x::acc))
    have eq : 2*xs.length+(x::acc).length+3+1 = 2*(x::xs).length+acc.length+3 := by simp; omega
    rw [eq] at h
    simpa [List.reverse_cons,List.append_assoc] using h

private theorem restoreOld (tail out acc : Word) :
    machine.Runs (frame 2 tail out acc) (2*tail.length+acc.length+4)
      (tail ++ acc.reverse ++ out) := by
  induction acc generalizing out with
  | nil =>
    have h := step (q := 2) (q' := 3) (i := tail) (o := out) (t := [])
      (a := .keep) (b := .keep) (c := .keep) rfl (copyTail tail out [])
    simpa using h
  | cons x xs ih =>
    have h := step (q := 2) (q' := 2) (i := tail) (o := out) (t := x::xs)
      (a := .keep) (b := .push x) (c := .pop) rfl (ih (x::out))
    have eq : 2*tail.length+xs.length+4+1 = 2*tail.length+(x::xs).length+4 := by simp; omega
    rw [eq] at h
    simpa [List.reverse_cons,List.append_assoc] using h

private theorem oldRead (old tail acc : Word) :
    machine.Runs (frame 0 (StackLookup.field old ++ tail) [] acc)
      (3*old.length+2*tail.length+acc.length+5) (tail ++ acc.reverse ++ old) := by
  induction old generalizing acc with
  | nil =>
    have h := step (q := 0) (q' := 2) (i := false::tail) (o := []) (t := acc)
      (a := .pop) (b := .keep) (c := .keep) rfl (restoreOld tail [] acc)
    simpa [StackLookup.field] using h
  | cons x xs ih =>
    have x₁ := step (q := 1) (q' := 0) (i := x::(StackLookup.field xs++tail))
      (o := []) (t := acc) (a := .pop) (b := .keep) (c := .push x) rfl (ih (x::acc))
    have h := step (q := 0) (q' := 1) (i := true::x::(StackLookup.field xs++tail))
      (o := []) (t := acc) (a := .pop) (b := .keep) (c := .keep) rfl x₁
    have eq : 3*xs.length+2*tail.length+(x::acc).length+5+1+1 =
        3*(x::xs).length+2*tail.length+acc.length+5 := by simp; omega
    rw [eq] at h
    simpa [StackLookup.field,List.reverse_cons,List.append_assoc] using h

def program : Program := .primitive machine

theorem program_runs (old tail : Word) :
    program.Runs (StackLookup.field old ++ tail) (3*old.length+2*tail.length+5) (tail++old) := by
  apply Program.Runs.primitive
  have init : machine.initial (StackLookup.field old ++ tail) =
      frame 0 (StackLookup.field old ++ tail) [] [] := by
    apply congrArg (fun stk : Fin 3 → Word => (⟨(0 : Fin 6),stk⟩ : Frame machine))
    funext j
    fin_cases j <;> rfl
  rw [init]
  simpa using oldRead old tail []

def queryInput (newKey value query : Word) (old : List (Word × Word)) : Word :=
  StackLookup.field (old.flatMap StackLookup.record) ++
    (StackLookup.field query ++ StackLookup.record (newKey,value))

def writeThenLookup : Program := .then program StackLookup.program

/-- Shadowing write followed by physical read. Other keys keep their old
lookup semantics, and writing an empty value still yields a successful read. -/
theorem writeThenLookup_runs (key value query : Word) (old : List (Word × Word)) :
    ∃ steps ≤ 5*(queryInput key value query old).length+8,
      writeThenLookup.Runs (queryInput key value query old) steps
        (StackLookup.outputWord (if query = key then some value else StackLookup.lookup query old)) := by
  let written := StackLookup.field query ++ StackLookup.record (key,value)
  let oldBits := old.flatMap StackLookup.record
  have put := program_runs oldBits written
  obtain ⟨t,ht,hr⟩ := StackLookup.program_runs query ((key,value)::old)
  have input : StackLookup.inputWord query ((key,value)::old) = written ++ oldBits := by
    simp [StackLookup.inputWord,written,oldBits,List.append_assoc]
  rw [input] at hr ht
  have len : (queryInput key value query old).length = 2*oldBits.length+1+written.length := by
    simp [queryInput,written,oldBits,List.length_append]
  refine ⟨(3*oldBits.length+2*written.length+5)+1+t,?_ ,?_⟩
  · rw [len]
    simp only [List.length_append] at ht
    omega
  · exact .then put hr

#print axioms program_runs
#print axioms writeThenLookup_runs

end WidthPaper.ReadTwo.StackWrite

