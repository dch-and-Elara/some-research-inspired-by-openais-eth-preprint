import ReadTwoEndpoint
import Mathlib.Tactic.FinCases

namespace WidthPaper.ReadTwo

/-- Exact nonhalting prefixes of the original physical stack machine. -/
inductive StackSteps (m : Machine) : Frame m → Nat → Frame m → Prop
  | nil (f) : StackSteps m f 0 f
  | cons {f q op g n}
      (h : m.action f.state (fun j => (f.stack j).head?) = some (q,op))
      (later : StackSteps m ⟨q,fun j => (op j).apply (f.stack j)⟩ n g) :
      StackSteps m f (n+1) g

theorem StackSteps.trans {m : Machine} {f g h : Frame m} {n p : Nat}
    (left : StackSteps m f n g) (right : StackSteps m g p h) :
    StackSteps m f (n+p) h := by
  induction left with
  | nil => simpa only [Nat.zero_add] using right
  | cons h _ ih =>
    simpa only [Nat.add_right_comm] using StackSteps.cons h (ih right)

theorem StackSteps.run {m : Machine} {f g : Frame m} {n t : Nat} {out : Word}
    (path : StackSteps m f n g) (later : m.Runs g t out) : m.Runs f (n+t) out := by
  induction path with
  | nil => simpa only [Nat.zero_add] using later
  | cons h _ ih =>
    simpa only [Nat.add_right_comm] using Machine.Runs.next h (ih later)

namespace StackLookup

def field : Word → Word
  | [] => [false]
  | b :: bs => true :: b :: field bs

def record (p : Word × Word) : Word := field p.1 ++ field p.2

def inputWord (key : Word) (rows : List (Word × Word)) : Word :=
  field key ++ rows.flatMap record

def outputWord : Option Word → Word
  | none => [false]
  | some w => true :: w

def lookup (key : Word) : List (Word × Word) → Option Word
  | [] => none
  | (k,v) :: rows => if key = k then some v else lookup key rows

def regs (i o q t v : Word) : Fin 5 → Word := ![i,o,q,t,v]
def ops (i o q t v : StackOp) : Fin 5 → StackOp := ![i,o,q,t,v]

private def tag (same : Bool) : Fin 14 := if same then 3 else 4
private def readKey (same : Bool) : Fin 14 := if same then 5 else 6
private def route (found : Bool) : Fin 14 := if found then 10 else 7

/-- A scan compares arbitrarily long keys using a saved key stack and a
second stack for the consumed prefix. The first matching value is emitted. -/
def machine : Machine where
  work := 3
  states := 14
  start := 0
  action q top :=
    let fail := some (13,ops .keep (.push false) .keep .keep .keep)
    match q.val with
    | 0 =>
      match top 0 with
      | some true => some (1,ops .pop .keep .keep .keep .keep)
      | some false => some (9,ops .pop .keep .keep .keep .keep)
      | none => fail
    | 1 =>
      match top 0 with
      | some b => some (0,ops .pop .keep .keep (.push b) .keep)
      | none => fail
    | 3 | 4 =>
      match top 0 with
      | some true => some (readKey (q.val == 3),ops .pop .keep .keep .keep .keep)
      | some false => some (route ((q.val == 3) && (top 2).isNone),ops .pop .keep .keep .keep .keep)
      | none => fail
    | 5 | 6 =>
      match top 0 with
      | none => fail
      | some b =>
        match top 2 with
        | none => some (tag false,ops .pop .keep .keep .keep .keep)
        | some c =>
          some (tag ((q.val == 5) && (b == c)),ops .pop .keep .pop (.push c) .keep)
    | 7 =>
      match top 0 with
      | some true => some (8,ops .pop .keep .keep .keep .keep)
      | some false => some (9,ops .pop .keep .keep .keep .keep)
      | none => fail
    | 8 =>
      match top 0 with
      | some _ => some (7,ops .pop .keep .keep .keep .keep)
      | none => fail
    | 9 =>
      match top 3 with
      | some b => some (9,ops .keep .keep (.push b) .pop .keep)
      | none => some (3,ops .keep .keep .keep .keep .keep)
    | 10 =>
      match top 0 with
      | some true => some (11,ops .pop .keep .keep .keep .keep)
      | some false => some (12,ops .pop .keep .keep .keep .keep)
      | none => fail
    | 11 =>
      match top 0 with
      | some b => some (10,ops .pop .keep .keep .keep (.push b))
      | none => fail
    | 12 =>
      match top 4 with
      | some b => some (12,ops .keep (.push b) .keep .keep .pop)
      | none => some (13,ops .keep (.push true) .keep .keep .keep)
    | _ => none

def frame (state : Fin 14) (i o q t v : Word) : Frame machine :=
  ⟨state,regs i o q t v⟩

private theorem step {s s' : Fin 14} {i o q t v : Word}
    {a b c d e : StackOp}
    (h : machine.action s (fun j => (regs i o q t v j).head?) =
      some (s',ops a b c d e)) :
    StackSteps machine (frame s i o q t v) 1
      (frame s' (a.apply i) (b.apply o) (c.apply q) (d.apply t) (e.apply v)) := by
  apply StackSteps.cons h
  have hf : (fun j => (ops a b c d e j).apply (regs i o q t v j)) =
      regs (a.apply i) (b.apply o) (c.apply q) (d.apply t) (e.apply v) := by
    funext j
    fin_cases j <;> rfl
  exact (congrArg (fun stk : Fin 5 → Word => (⟨s',stk⟩ : Frame machine)) hf).symm ▸
    StackSteps.nil _

private theorem query_load (key tail moved : Word) :
    StackSteps machine (frame 0 (field key ++ tail) [] [] moved []) (2*key.length+1)
      (frame 9 tail [] [] (key.reverse ++ moved) []) := by
  induction key generalizing moved with
  | nil =>
    exact step (s := 0) (s' := 9) (i := false::tail) (o := []) (q := [])
      (t := moved) (v := []) (a := .pop) (b := .keep) (c := .keep) (d := .keep) (e := .keep) rfl
  | cons b bs ih =>
    have h := step (s := 0) (i := true::b::(field bs ++ tail)) (o := []) (q := [])
      (t := moved) (v := []) (a := .pop) (b := .keep) (c := .keep) (d := .keep) (e := .keep) rfl
    have h' := step (s := 1) (i := b::(field bs ++ tail)) (o := []) (q := [])
      (t := moved) (v := []) (a := .pop) (b := .keep) (c := .keep) (d := .push b) (e := .keep) rfl
    have hr := h.trans (h'.trans (ih (b :: moved)))
    have time : 1+(1+(2*bs.length+1)) = 2*(b :: bs).length+1 := by simp; omega
    rw [time] at hr
    simpa [field,List.reverse_cons,List.append_assoc] using hr

private theorem restore (tail leftover moved : Word) :
    StackSteps machine (frame 9 tail [] leftover moved []) (moved.length+1)
      (frame 3 tail [] (moved.reverse ++ leftover) [] []) := by
  induction moved generalizing leftover with
  | nil =>
    exact step (s := 9) (s' := 3) (i := tail) (o := []) (q := leftover)
      (t := []) (v := []) (a := .keep) (b := .keep) (c := .keep) (d := .keep) (e := .keep) rfl
  | cons b bs ih =>
    have h := step (s := 9) (i := tail) (o := []) (q := leftover) (t := b::bs) (v := [])
      (a := .keep) (b := .keep) (c := .push b) (d := .pop) (e := .keep) rfl
    have hr := h.trans (ih (b :: leftover))
    have time : 1+(bs.length+1) = (b :: bs).length+1 := by simp; omega
    rw [time] at hr
    simpa [List.reverse_cons,List.append_assoc] using hr

private def inspect : Word → Word → Word → Bool → Bool × Word × Word
  | [], q, moved, same => (same && q.isEmpty,q,moved)
  | b :: bs, q, moved, same =>
    match q with
    | [] => inspect bs [] moved false
    | c :: cs => inspect bs cs (c::moved) (same && (b == c))

private theorem inspect_eq (a b moved : Word) (same : Bool) :
    (inspect a b moved same).1 = true ↔ same = true ∧ a = b := by
  induction a generalizing b moved same with
  | nil => cases b <;> simp [inspect]
  | cons c cs ih =>
    cases b with
    | nil => simp [inspect,ih]
    | cons d ds => simp [inspect,ih,and_assoc]

private theorem inspect_keeps (a b moved : Word) (same : Bool) :
    (inspect a b moved same).2.2.reverse ++ (inspect a b moved same).2.1 = moved.reverse ++ b := by
  induction a generalizing b moved same with
  | nil => rfl
  | cons c cs ih =>
    cases b with
    | nil => simp [inspect,ih]
    | cons d ds => simp [inspect,ih,List.reverse_cons,List.append_assoc]

private theorem inspect_moves (a b moved : Word) (same : Bool) :
    (inspect a b moved same).2.2.length ≤ moved.length+a.length := by
  induction a generalizing b moved same with
  | nil => simp [inspect]
  | cons c cs ih =>
    cases b with
    | nil =>
      simp only [inspect,List.length_cons]
      have h := ih [] moved false
      omega
    | cons d ds =>
      simp only [inspect,List.length_cons]
      have h := ih ds (d::moved) (same && (c == d))
      simp only [List.length_cons] at h
      omega

private theorem scan_key (a b moved tail : Word) (same : Bool) :
    let r := inspect a b moved same
    StackSteps machine (frame (tag same) (field a ++ tail) [] b moved []) (2*a.length+1)
      (frame (route r.1) tail [] r.2.1 r.2.2 []) := by
  induction a generalizing b moved same with
  | nil =>
    have rr (qs : Word) (same : Bool) :=
      step (s := tag same) (s' := route (same && qs.isEmpty)) (i := false::tail)
        (o := []) (q := qs) (t := moved) (v := [])
        (a := .pop) (b := .keep) (c := .keep) (d := .keep) (e := .keep)
        (by cases same <;> cases qs <;> rfl)
    exact rr b same
  | cons c cs ih =>
    have h : StackSteps machine (frame (tag same) (true :: c :: (field cs ++ tail)) [] b moved []) 1
        (frame (readKey same) (c :: (field cs ++ tail)) [] b moved []) := by
      exact step (s := tag same) (s' := readKey same) (i := true::c::(field cs++tail))
        (o := []) (q := b) (t := moved) (v := [])
        (a := .pop) (b := .keep) (c := .keep) (d := .keep) (e := .keep) (by cases same <;> rfl)
    cases b with
    | nil =>
      have h' : StackSteps machine (frame (readKey same) (c :: (field cs ++ tail)) [] [] moved []) 1
          (frame (tag false) (field cs ++ tail) [] [] moved []) := by
        exact step (s := readKey same) (s' := tag false) (i := c::(field cs++tail))
          (o := []) (q := []) (t := moved) (v := [])
          (a := .pop) (b := .keep) (c := .keep) (d := .keep) (e := .keep) (by cases same <;> rfl)
      have hh := h.trans (h'.trans (ih [] moved false))
      simp only [field, inspect,List.cons_append] at *
      have ht : 1+(1+(2*cs.length+1)) = 2*(c::cs).length+1 := by simp; omega
      rw [ht] at hh
      exact hh
    | cons d ds =>
      have h' : StackSteps machine (frame (readKey same) (c :: (field cs ++ tail)) [] (d::ds) moved []) 1
          (frame (tag (same && (c == d))) (field cs ++ tail) [] ds (d :: moved) []) := by
        exact step (s := readKey same) (s' := tag (same && (c == d))) (i := c::(field cs++tail))
          (o := []) (q := d::ds) (t := moved) (v := [])
          (a := .pop) (b := .keep) (c := .pop) (d := .push d) (e := .keep) (by cases same <;> rfl)
      have hh := h.trans (h'.trans (ih ds (d::moved) (same && (c == d))))
      simp only [field, inspect,List.cons_append] at *
      have ht : 1+(1+(2*cs.length+1)) = 2*(c::cs).length+1 := by simp; omega
      rw [ht] at hh
      exact hh

private theorem skipValue (val tail q moved : Word) :
    StackSteps machine (frame 7 (field val ++ tail) [] q moved []) (2*val.length+1)
      (frame 9 tail [] q moved []) := by
  induction val with
  | nil =>
    exact step (s := 7) (s' := 9) (i := false::tail) (o := []) (q := q)
      (t := moved) (v := []) (a := .pop) (b := .keep) (c := .keep) (d := .keep) (e := .keep) rfl
  | cons b bs ih =>
    have h := step (s := 7) (i := true::b::(field bs ++ tail)) (o := []) (q := q)
      (t := moved) (v := []) (a := .pop) (b := .keep) (c := .keep) (d := .keep) (e := .keep) rfl
    have h' := step (s := 8) (i := b::(field bs ++ tail)) (o := []) (q := q)
      (t := moved) (v := []) (a := .pop) (b := .keep) (c := .keep) (d := .keep) (e := .keep) rfl
    have rr := h.trans (h'.trans ih)
    have eq : 1+(1+(2*bs.length+1)) = 2*(b::bs).length+1 := by simp; omega
    rw [eq] at rr
    exact rr

private theorem result_emit (tail q t digits out : Word) :
    machine.Runs (frame 12 tail out q t digits) (digits.length+2)
      (true :: (digits.reverse ++ out)) := by
  induction digits generalizing out with
  | nil =>
    have h := step (s := 12) (i := tail) (o := out) (q := q)
      (t := t) (v := []) (a := .keep) (b := .push true) (c := .keep) (d := .keep) (e := .keep) rfl
    exact h.run (Machine.Runs.halt rfl)
  | cons b bs ih =>
    have h := step (s := 12) (i := tail) (o := out) (q := q)
      (t := t) (v := b::bs) (a := .keep) (b := .push b) (c := .keep) (d := .keep) (e := .pop) rfl
    have rr := h.run (ih (b::out))
    have ht : 1+(bs.length+2) = (b::bs).length+2 := by simp; omega
    rw [ht] at rr
    simpa [List.reverse_cons,List.append_assoc] using rr

private theorem value_read (val tail q moved acc : Word) :
    machine.Runs (frame 10 (field val ++ tail) [] q moved acc)
      (3*val.length+acc.length+3) (true :: (acc.reverse ++ val)) := by
  induction val generalizing acc with
  | nil =>
    have h := step (s := 10) (i := false::tail) (o := []) (q := q)
      (t := moved) (v := acc) (a := .pop) (b := .keep) (c := .keep) (d := .keep) (e := .keep) rfl
    simpa [field,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using
      (h.run (result_emit tail q moved acc []))
  | cons b bs ih =>
    have h := step (s := 10) (i := true::b::(field bs ++ tail)) (o := []) (q := q)
      (t := moved) (v := acc) (a := .pop) (b := .keep) (c := .keep) (d := .keep) (e := .keep) rfl
    have h' := step (s := 11) (i := b::(field bs ++ tail)) (o := []) (q := q)
      (t := moved) (v := acc) (a := .pop) (b := .keep) (c := .keep) (d := .keep) (e := .push b) rfl
    have rr := h.run (h'.run (ih (b::acc)))
    have ht : 1+(1+(3*bs.length+(b::acc).length+3)) = 3*(b::bs).length+acc.length+3 := by simp; omega
    rw [ht] at rr
    simpa [field,List.reverse_cons,List.append_assoc] using rr

@[simp] theorem length_field (w : Word) : (field w).length = 2*w.length+1 := by
  induction w with
  | nil => rfl
  | cons b bs ih => simp [field,ih]; omega

private theorem scan_records (rows : List (Word × Word)) (key : Word) :
    ∃ steps ≤ 3*(rows.flatMap record).length+2,
      machine.Runs (frame 3 (rows.flatMap record) [] key [] []) steps (outputWord (lookup key rows)) := by
  induction rows with
  | nil =>
    have h := step (s := 3) (i := []) (o := []) (q := key) (t := []) (v := [])
      (a := .keep) (b := .push false) (c := .keep) (d := .keep) (e := .keep) rfl
    exact ⟨2, by simp, h.run (.halt rfl)⟩
  | cons row rows ih =>
    obtain ⟨k,v⟩ := row
    let tail := rows.flatMap record
    let r := inspect k key [] true
    have h := scan_key k key [] (field v ++ tail) true
    change StackSteps machine (frame 3 (field k ++ (field v ++ tail)) [] key [] [])
      (2*k.length+1) (frame (route r.1) (field v ++ tail) [] r.2.1 r.2.2 []) at h
    have len : (((k,v)::rows).flatMap record).length =
        2*k.length+1+(2*v.length+1)+tail.length := by
      simp [record,tail,List.length_append,Nat.add_assoc]
    by_cases hit : r.1 = true
    · have eq : key = k := ((inspect_eq k key [] true).mp hit).2.symm
      have hroute : route r.1 = 10 := by simp [route,hit]
      rw [hroute] at h
      have hr := h.run (value_read v tail r.2.1 r.2.2 [])
      refine ⟨2*k.length+1+(3*v.length+0+3), ?_, ?_⟩
      · rw [len]
        omega
      · simpa [record,lookup,eq,outputWord,tail,List.append_assoc] using hr
    · have ne : key ≠ k := fun e => hit ((inspect_eq k key [] true).mpr ⟨rfl,e.symm⟩)
      have hf : r.1 = false := Bool.eq_false_of_not_eq_true hit
      have hroute : route r.1 = 7 := by simp [route,hf]
      rw [hroute] at h
      have hr := restore tail r.2.1 r.2.2
      have keep : r.2.2.reverse ++ r.2.1 = key := by simpa [r] using inspect_keeps k key [] true
      rw [keep] at hr
      obtain ⟨t,ht,hrun⟩ := ih
      have run := h.run ((skipValue v tail r.2.1 r.2.2).run (hr.run hrun))
      refine ⟨(2*k.length+1)+((2*v.length+1)+(r.2.2.length+1+t)), ?_, ?_⟩
      · have hm : r.2.2.length ≤ k.length := by simpa [r] using inspect_moves k key [] true
        rw [len]
        change t ≤ 3*tail.length+2 at ht
        omega
      · simpa [record,lookup,ne,tail,List.append_assoc] using run

def program : Program := .primitive machine

/-- On an actual record stream, a total bound for a physical lookup,
including failed lookup and exact preservation of empty values. -/
theorem program_runs (key : Word) (rows : List (Word × Word)) :
    ∃ n ≤ 3*(inputWord key rows).length+4,
      program.Runs (inputWord key rows) n (outputWord (lookup key rows)) := by
  let input := rows.flatMap record
  have pre := query_load key input []
  have restoreKey : StackSteps machine (frame 9 input [] [] (key.reverse ++ []) [])
      (key.length+1) (frame 3 input [] key [] []) := by
    have rr := restore input [] key.reverse
    rw [List.length_reverse,List.reverse_reverse,List.append_nil] at rr
    rw [List.append_nil]
    exact rr
  obtain ⟨t,ht,hr⟩ := scan_records rows key
  have run := pre.run (restoreKey.run hr)
  have init : machine.initial (inputWord key rows) = frame 0 (inputWord key rows) [] [] [] [] := by
    apply congrArg (fun stk : Fin 5 → Word => (⟨(0 : Fin 14),stk⟩ : Frame machine))
    funext j
    fin_cases j <;> rfl
  refine ⟨2*key.length+1+(key.length+1+t), ?_, .primitive ?_⟩
  · rw [inputWord,List.length_append,length_field]
    omega
  · rw [init]
    exact run

#print axioms program_runs

end StackLookup
end WidthPaper.ReadTwo

