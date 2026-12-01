import ReadTwoEndpoint
import Mathlib.Tactic.FinCases

namespace WidthPaper.ReadTwo.StackNat

/-- Return a field's original most-significant-first digits and untouched suffix. -/
def readField : Reader Word := fun w => do
  let (n, s) ← readPrefixLength w
  if n ≤ s.length then some (s.take n,s.drop n) else none

def resultWord : Option (Word × Word) → Word
  | none => [false]
  | some (digits,tail) => true :: pairWord digits tail

theorem readNat_from_field (w : Word) :
    readNat w = (readField w).map fun (digits,tail) => (readDigits 0 digits,tail) := by
  unfold readNat readField
  cases readPrefixLength w with
  | none => rfl
  | some p =>
    obtain ⟨n,s⟩ := p
    by_cases h : n ≤ s.length <;> simp [h]

def regs (input out ticks digits : Word) : Fin 4 → Word :=
  ![input,out,ticks,digits]

def ops (input out ticks digits : StackOp) : Fin 4 → StackOp :=
  ![input,out,ticks,digits]

/-- Read one self-delimiting natural. Prefix counters are unary tokens;
the payload is moved as bits without converting its magnitude to unary. -/
def machine : Machine where
  work := 2
  states := 7
  start := 0
  action q top :=
    match q.val with
    | 0 =>
      match top 0 with
      | none => some (6,ops .keep (.push false) .keep .keep)
      | some true => some (0,ops .pop .keep (.push true) .keep)
      | some false => some (1,ops .pop .keep .keep .keep)
    | 1 =>
      match top 2 with
      | none => some (2,ops .keep .keep .keep .keep)
      | some _ =>
        match top 0 with
        | none => some (6,ops .keep (.push false) .keep .keep)
        | some b => some (1,ops .pop .keep .pop (.push b))
    | 2 =>
      match top 0 with
      | none => some (3,ops .keep .keep .keep .keep)
      | some b => some (2,ops .pop .keep (.push b) .keep)
    | 3 =>
      match top 2 with
      | none => some (4,ops .keep .keep .keep .keep)
      | some b => some (3,ops .keep (.push b) .pop .keep)
    | 4 =>
      match top 3 with
      | none => some (5,ops .keep (.push false) .keep .keep)
      | some b => some (4,ops .keep (.push b) (.push true) .pop)
    | 5 =>
      match top 2 with
      | none => some (6,ops .keep (.push true) .keep .keep)
      | some _ => some (5,ops .keep (.push true) .pop .keep)
    | _ => none

def frame (q : Fin 7) (i o c d : Word) : Frame machine := ⟨q,regs i o c d⟩

private theorem vector_apply (a b c d : StackOp) (i o t p : Word) :
    (fun j => (ops a b c d j).apply (regs i o t p j)) =
      regs (a.apply i) (b.apply o) (c.apply t) (d.apply p) := by
  funext j
  fin_cases j <;> rfl

private theorem step {q q' : Fin 7} {i o c d : Word} {a b u v : StackOp}
    {t : Nat} {out : Word}
    (h : machine.action q (fun j => (regs i o c d j).head?) = some (q',ops a b u v))
    (later : machine.Runs (frame q' (a.apply i) (b.apply o) (u.apply c) (v.apply d)) t out) :
    machine.Runs (frame q i o c d) (t+1) out := by
  refine Machine.Runs.next h ?_
  change machine.Runs ⟨q',fun j => (ops a b u v j).apply (regs i o c d j)⟩ t out
  exact (congrArg (fun stk : Fin 4 → Word => (⟨q',stk⟩ : Frame machine))
    (vector_apply a b u v i o c d)).symm ▸ later

private theorem stop (i o c d : Word) : machine.Runs (frame 6 i o c d) 1 o :=
  .halt rfl

private theorem len_loop (ticks out : Word) :
    machine.Runs (frame 5 [] out ticks []) (ticks.length+2)
      (true :: (List.replicate ticks.length true ++ out)) := by
  induction ticks generalizing out with
  | nil => exact step rfl (stop [] (true :: out) [] [])
  | cons b ticks ih =>
    have run := step (q := 5) (i := []) (o := out) (c := b :: ticks) (d := [])
      (a := .keep) (b := .push true) (u := .pop) (v := .keep) rfl (ih (true :: out))
    simpa [List.replicate_succ',List.append_assoc] using run

private theorem digits_loop (rev out ticks : Word) :
    machine.Runs (frame 4 [] out ticks rev) (2*rev.length+ticks.length+3)
      (true :: (List.replicate (rev.length+ticks.length) true ++
        false :: (rev.reverse ++ out))) := by
  induction rev generalizing out ticks with
  | nil =>
    have h := step (q := 4) (i := []) (o := out) (c := ticks) (d := [])
      (a := .keep) (b := .push false) (u := .keep) (v := .keep)
      rfl (len_loop ticks (false :: out))
    simp only [List.length_nil,List.reverse_nil,List.nil_append,Nat.mul_zero,Nat.zero_add] at *
    exact h
  | cons b rev ih =>
    have hl := ih (b :: out) (true :: ticks)
    have h := step (q := 4) (i := []) (o := out) (c := ticks) (d := b :: rev)
      (a := .keep) (b := .push b) (u := .push true) (v := .pop) rfl hl
    have time : 2*rev.length+(true :: ticks).length+3+1 =
        2*(b :: rev).length+ticks.length+3 := by simp; omega
    rw [time] at h
    simpa [List.reverse_cons,List.append_assoc,Nat.succ_add,Nat.add_assoc] using h

private theorem suffix_output (rev out digits : Word) :
    machine.Runs (frame 3 [] out rev digits) (rev.length+2*digits.length+4)
      (true :: (List.replicate digits.length true ++ false :: (digits.reverse ++ rev.reverse ++ out))) := by
  induction rev generalizing out with
  | nil =>
    have h := step (q := 3) (i := []) (o := out) (c := []) (d := digits)
      (a := .keep) (b := .keep) (u := .keep) (v := .keep) rfl (digits_loop digits out [])
    simpa using h
  | cons b rev ih =>
    have h := step (q := 3) (i := []) (o := out) (c := b :: rev) (d := digits)
      (a := .keep) (b := .push b) (u := .pop) (v := .keep) rfl (ih (b :: out))
    have time : rev.length+2*digits.length+4+1 =
        (b :: rev).length+2*digits.length+4 := by simp; omega
    rw [time] at h
    simpa [List.reverse_cons,List.append_assoc] using h

private theorem suffix_buffer (input rev digits : Word) :
    machine.Runs (frame 2 input [] rev digits) (2*input.length+rev.length+2*digits.length+5)
      (true :: (List.replicate digits.length true ++ false :: (digits.reverse ++ rev.reverse ++ input))) := by
  induction input generalizing rev with
  | nil =>
    have h := step (q := 2) (i := []) (o := []) (c := rev) (d := digits)
      (a := .keep) (b := .keep) (u := .keep) (v := .keep) rfl (suffix_output rev [] digits)
    simpa [List.append_assoc] using h
  | cons b input ih =>
    have h := step (q := 2) (i := b :: input) (o := []) (c := rev) (d := digits)
      (a := .pop) (b := .keep) (u := .push b) (v := .keep) rfl (ih (b :: rev))
    have time : 2*input.length+(b :: rev).length+2*digits.length+5+1 =
        2*(b :: input).length+rev.length+2*digits.length+5 := by simp; omega
    rw [time] at h
    simpa [List.reverse_cons,List.append_assoc] using h

private theorem payload_ok (ticks digits tail acc : Word) (h : ticks.length = digits.length) :
    machine.Runs (frame 1 (digits ++ tail) [] ticks acc)
      (3*digits.length+2*tail.length+2*acc.length+6)
      (resultWord (some (acc.reverse ++ digits,tail))) := by
  induction digits generalizing ticks acc with
  | nil =>
    have ht : ticks = [] := List.length_eq_zero_iff.mp h
    subst ticks
    have rr := step (q := 1) (i := tail) (o := []) (c := []) (d := acc)
      (a := .keep) (b := .keep) (u := .keep) (v := .keep) rfl (suffix_buffer tail [] acc)
    simpa [resultWord,pairWord,List.append_assoc] using rr
  | cons b ds ih =>
    cases ticks with
    | nil => simp at h
    | cons k ks =>
      have hlen : ks.length = ds.length := by simpa using h
      have rr := step (q := 1) (i := (b :: ds) ++ tail) (o := []) (c := k :: ks) (d := acc)
        (a := .pop) (b := .keep) (u := .pop) (v := .push b) rfl (ih ks (b :: acc) hlen)
      have time : 3*ds.length+2*tail.length+2*(b :: acc).length+6+1 =
          3*(b :: ds).length+2*tail.length+2*acc.length+6 := by simp; omega
      rw [time] at rr
      simpa [List.reverse_cons,List.append_assoc] using rr

private theorem payload_bad (ticks input acc : Word) (h : input.length < ticks.length) :
    machine.Runs (frame 1 input [] ticks acc) (input.length+2) [false] := by
  induction input generalizing ticks acc with
  | nil =>
    cases ticks with
    | nil => simp at h
    | cons k ks =>
      exact step (q := 1) (i := []) (o := []) (c := k :: ks) (d := acc)
        (a := .keep) (b := .push false) (u := .keep) (v := .keep)
        rfl (stop [] [false] (k :: ks) acc)
  | cons b input ih =>
    cases ticks with
    | nil => simp at h
    | cons k ks =>
      have h' : input.length < ks.length := by simpa using h
      have rr := step (q := 1) (i := b :: input) (o := []) (c := k :: ks) (d := acc)
        (a := .pop) (b := .keep) (u := .pop) (v := .push b) rfl (ih ks (b :: acc) h')
      simpa only [List.length_cons,Nat.add_right_comm] using rr

private theorem prefix_loop (input ticks : Word) :
    ∃ t ≤ 2*input.length+ticks.length+5,
      machine.Runs (frame 0 input [] ticks []) t
        (resultWord (do
          let (n,s) ← readPrefixLength input
          let k := n+ticks.length
          if k ≤ s.length then some (s.take k,s.drop k) else none)) := by
  induction input generalizing ticks with
  | nil =>
    exact ⟨2,by simp,
      step (q := 0) (i := []) (o := []) (c := ticks) (d := [])
        (a := .keep) (b := .push false) (u := .keep) (v := .keep)
        rfl (stop [] [false] ticks [])⟩
  | cons b input ih =>
    cases b with
    | false =>
      by_cases h : ticks.length ≤ input.length
      · let ds := input.take ticks.length
        let tail := input.drop ticks.length
        have hz : ds ++ tail = input := List.take_append_drop _ _
        have hd : ds.length = ticks.length := by
          simp [ds,List.length_take,Nat.min_eq_left h]
        have hl : tail.length = input.length - ticks.length := List.length_drop
        have hp := payload_ok ticks ds tail [] hd.symm
        rw [hz] at hp
        have rr := step (q := 0) (i := false :: input) (o := []) (c := ticks) (d := [])
          (a := .pop) (b := .keep) (u := .keep) (v := .keep) rfl hp
        refine ⟨3*ds.length+2*tail.length+2*(([] : Word).length)+6+1, ?_, ?_⟩
        · simp only [List.length_cons,List.length_nil,Nat.mul_zero,Nat.add_zero]
          omega
        · simpa [readPrefixLength,h,ds,tail] using rr
      · have rr := step (q := 0) (i := false :: input) (o := []) (c := ticks) (d := [])
          (a := .pop) (b := .keep) (u := .keep) (v := .keep)
          rfl (payload_bad ticks input [] (by omega))
        exact ⟨input.length+2+1, by simp; omega, by simpa [readPrefixLength,h] using rr⟩
    | true =>
      obtain ⟨t, ht, hr⟩ := ih (true :: ticks)
      have rr := step (q := 0) (i := true :: input) (o := []) (c := ticks) (d := [])
        (a := .pop) (b := .keep) (u := .push true) (v := .keep) rfl hr
      refine ⟨t+1, ?_, ?_⟩
      · simp only [List.length_cons] at ht ⊢
        omega
      · cases he : readPrefixLength input with
        | none => simpa [readPrefixLength,he] using rr
        | some x =>
          obtain ⟨n,s⟩ := x
          simpa [readPrefixLength,he,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using rr

/-- Actual total field-decoding program, including missing prefix separators
and truncated payloads. A success preserves every unread bit. -/
def program : Program := .primitive machine

theorem program_runs (w : Word) :
    ∃ steps ≤ 2*w.length+5, program.Runs w steps (resultWord (readField w)) := by
  obtain ⟨t,ht,hr⟩ := prefix_loop w []
  have init : machine.initial w = frame 0 w [] [] [] := by
    apply congrArg (fun stk : Fin 4 → Word => (⟨(0 : Fin 7),stk⟩ : Frame machine))
    funext j
    fin_cases j <;> rfl
  refine ⟨t,by simpa using ht,.primitive ?_⟩
  rw [init]
  simpa [readField] using hr

#print axioms readNat_from_field
#print axioms program_runs

end WidthPaper.ReadTwo.StackNat

