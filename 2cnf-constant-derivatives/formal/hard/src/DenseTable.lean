import StackScans
import ReadTwoStackLookup

set_option autoImplicit false

namespace WidthPaper.ReductionComplete.DenseTable

open FinalHard.Blocks ReadTwo

/-- Consecutive ranks are allocated from the number of keys already
written. Neither key values nor the declared variable bound are used as
loop limits. Table entries use the existing tagged key/value encoding. -/
def rows (keys : List Word) (nextRank : Nat) : List (Word × Word) :=
  match keys with
  | [] => []
  | k::ks => (k,marks nextRank) :: rows ks (nextRank+1)

def keyWire (keys : List Word) : Word := keys.flatMap StackLookup.field

def rowWire (keys : List Word) (rank : Nat) : Word :=
  (rows keys rank).flatMap StackLookup.record

def regs (b : Store 4) (i o n r : Word) : Store 4 := fun j =>
  if j.val = 0 then i else if j.val = 2 then o else if j.val = 3 then n
  else if j.val = 4 then r else b j

private def ops (i o n r : StackOp) (j : Bank 4) : StackOp :=
  if j.val = 0 then i else if j.val = 2 then o else if j.val = 3 then n
  else if j.val = 4 then r else .keep

/-- Copy one tagged key to the reversed table, emit the current rank
as a tagged unary value, and restore the rank stack with one extra mark. -/
abbrev entry : Block 4 where
  states := 7
  entry := 0
  action q v :=
    let go (q' : Fin 7) (i o n r : StackOp) := some (q',ops i o n r)
    match q.val with
    | 0 =>
      match v 0 with
      | some true => go 1 .pop (.push true) .keep .keep
      | some false => go 2 .pop (.push false) .keep .keep
      | none => none
    | 1 =>
      match v 0 with
      | some b => go 0 .pop (.push b) .keep .keep
      | none => none
    | 2 =>
      if (v 3).isNone then go 4 .keep (.push false) (.push true) .keep
      else go 3 .keep (.push true) .pop (.push true)
    | 3 => go 2 .keep (.push true) .keep .keep
    | 4 =>
      if (v 4).isNone then go 6 .keep .keep .keep .keep
      else go 4 .keep .keep (.push true) .pop
    | _ => none

private theorem step {base : Store 4} {q q' : Fin 7} {i o n r : Word}
    {a c d e : StackOp} {t : Nat} {out : Store 4}
    (h : entry.action q (tops (regs base i o n r)) = some (q',ops a c d e))
    (hr : entry.Exec q' (regs base (a.apply i) (c.apply o) (d.apply n) (e.apply r)) t out) :
    entry.Exec q (regs base i o n r) (t+1) out := by
  apply Block.Exec.step h
  have eq : update (ops a c d e) (regs base i o n r) =
      regs base (a.apply i) (c.apply o) (d.apply n) (e.apply r) := by
    funext j
    fin_cases j <;> rfl
  rwa [eq]

private theorem restore (base : Store 4) (i o : Word) (m n : Nat) :
    entry.Exec 4 (regs base i o (marks m) (marks n)) (n+2)
      (regs base i o (marks (m+n)) []) := by
  induction n generalizing m with
  | zero => exact step (q' := 6) (a := .keep) (c := .keep) (d := .keep) (e := .keep) rfl (.done rfl)
  | succ n ih =>
    have hr := step (q := 4) (q' := 4) (i := i) (o := o) (n := marks m) (r := true::marks n)
      (a := .keep) (c := .keep) (d := .push true) (e := .pop) rfl (ih (m+1))
    simpa only [← marks_cons,Nat.add_right_comm] using hr

private theorem emitRank (base : Store 4) (i o : Word) (m n : Nat) :
    entry.Exec 2 (regs base i o (marks m) (marks n)) (3*m+n+3)
      (regs base i ((StackLookup.field (marks m)).reverse++o) (marks (m+n+1)) []) := by
  induction m generalizing n o with
  | zero =>
    have hr := step (q := 2) (q' := 4) (i := i) (o := o) (n := []) (r := marks n)
      (a := .keep) (c := .push false) (d := .push true) (e := .keep) rfl (restore base i (false::o) 1 n)
    simpa only [marks_zero,StackLookup.field,List.reverse_singleton,List.singleton_append,
      Nat.mul_zero,Nat.zero_add,Nat.add_zero,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using hr
  | succ m ih =>
    have hd := step (q := 3) (q' := 2) (i := i) (o := true::o) (n := marks m) (r := true::marks n)
      (a := .keep) (c := .push true) (d := .keep) (e := .keep) rfl (ih (true::true::o) (n+1))
    have ht := step (q := 2) (q' := 3) (i := i) (o := o) (n := true::marks m) (r := marks n)
      (a := .keep) (c := .push true) (d := .pop) (e := .push true) rfl hd
    have time : 3*m+(n+1)+3+1+1 = 3*(m+1)+n+3 := by omega
    have rank : m+(n+1)+1 = m+1+n+1 := by omega
    rw [time,rank] at ht
    simpa only [← marks_cons,StackLookup.field,List.reverse_cons,List.append_assoc,
      List.singleton_append] using ht

private theorem emitKey (base : Store 4) (key tail acc : Word) (n : Nat) :
    entry.Run (regs base (StackLookup.field key++tail) acc (marks n) [])
      (2*key.length+3*n+4)
      (regs base tail ((StackLookup.record (key,marks n)).reverse++acc) (marks (n+1)) []) := by
  induction key generalizing acc with
  | nil =>
    have h := step (q := 0) (q' := 2) (i := false::tail) (o := acc) (n := marks n) (r := [])
      (a := .pop) (c := .push false) (d := .keep) (e := .keep) rfl (emitRank base tail (false::acc) n 0)
    simpa only [StackLookup.field,StackLookup.record,List.singleton_append,List.reverse_cons,
      List.reverse_nil,List.nil_append,List.reverse_append,List.append_assoc,marks_zero,
      List.length_nil,Nat.mul_zero,Nat.zero_add,Nat.add_zero,Nat.add_assoc] using h
  | cons b bs ih =>
    have hd := step (q := 1) (q' := 0) (i := b::(StackLookup.field bs++tail)) (o := true::acc)
      (n := marks n) (r := []) (a := .pop) (c := .push b) (d := .keep) (e := .keep)
      rfl (ih (b::true::acc))
    have ht := step (q := 0) (q' := 1) (i := true::b::(StackLookup.field bs++tail)) (o := acc)
      (n := marks n) (r := []) (a := .pop) (c := .push true) (d := .keep) (e := .keep) rfl hd
    have time : 2*bs.length+3*n+4+1+1 = 2*(b::bs).length+3*n+4 := by simp; omega
    rw [time] at ht
    simpa only [StackLookup.field,StackLookup.record,List.cons_append,List.reverse_cons,
      List.append_assoc,List.singleton_append] using ht

def emit : Block 4 := Block.loop (nonempty 0) entry

private theorem tagged_length (k : Word) : (StackLookup.field k).length = 2*k.length+1 := by
  induction k with
  | nil => rfl
  | cons b bs ih => simp only [StackLookup.field,List.length_cons,ih]; omega

theorem emit_runs (base : Store 4) (keys : List Word) (acc : Word) (rank cap : Nat)
    (hcap : rank+keys.length ≤ cap) :
    ∃ t ≤ (keyWire keys).length+(3*cap+4)*keys.length+1,
      emit.Run (regs base (keyWire keys) acc (marks rank) []) t
        (regs base [] ((rowWire keys rank).reverse++acc) (marks (rank+keys.length)) []) := by
  induction keys generalizing acc rank with
  | nil => exact ⟨1,by simp [keyWire],Block.loop_done rfl⟩
  | cons k ks ih =>
    obtain ⟨t,ht,hr⟩ := ih ((StackLookup.record (k,marks rank)).reverse++acc) (rank+1)
      (by simpa only [List.length_cons,Nat.add_right_comm] using hcap)
    have first := emitKey base k (keyWire ks) acc rank
    have cond : nonempty 0 (tops (regs base (StackLookup.field k ++ keyWire ks) acc (marks rank) [])) = true := by
      cases k <;> rfl
    have run := Block.loop_step (cond := nonempty 0) cond first hr
    have len := tagged_length k
    refine ⟨2*k.length+3*rank+4+t+1,?_,?_⟩
    · simp only [keyWire,List.flatMap_cons,List.length_append,List.length_cons,len]
      rw [Nat.mul_add,Nat.mul_one]
      change t ≤ (ks.flatMap StackLookup.field).length+(3*cap+4)*ks.length+1 at ht
      simp only [List.length_cons] at hcap
      omega
    · simpa only [keyWire,rowWire,rows,List.flatMap_cons,List.reverse_append,List.append_assoc,
        List.length_cons,Nat.add_right_comm] using run

#print axioms emit_runs

end WidthPaper.ReductionComplete.DenseTable

