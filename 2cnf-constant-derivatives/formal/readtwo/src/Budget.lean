import DPCap
import ReadTwoBinaryCounter
import ReadTwoCanonicalDigits

namespace WidthPaper.ReadTwo.Complete.Budget

set_option autoImplicit false
set_option maxHeartbeats 3500000

open StackBinaryCounter (subtractOne value subtractOne_value)

/-- The budget uses its original binary digits. A delimiter in the
event word spends one unit, until the binary budget is exhausted. -/
def machine : Machine where
  work := 4
  states := 11
  start := 0
  action q top :=
    let go (s : Fin 11) (i o d t r a : StackOp) := some (s,![i,o,d,t,r,a])
    let fail := go 10 .keep (.push false) .keep .keep .keep .keep
    match q.val, top 0 with
    | 0, some true => go 1 .pop .keep .keep .keep .keep .keep
    | 0, some false => go 2 .pop .keep .keep .keep .keep .keep
    | 1, some b => go 0 .pop .keep (.push b) .keep .keep .keep
    | 2, some true => go 2 .pop .keep .keep .keep (.push true) .keep
    | 2, some false => go 3 .pop .keep .keep .keep (.push false) .keep
    | 2, none | 6, none => go 7 .keep .keep .keep .keep .keep .keep
    | 6, some b => go 6 .pop .keep .keep .keep (.push b) .keep
    | 3, _ =>
      match top 2 with
      | none => go 6 .keep .keep .keep .keep .keep .keep
      | some false => go 3 .keep .keep .pop (.push true) .keep .keep
      | some true => go 4 .keep .keep .pop .keep .keep (.push true)
    | 4, _ => go 5 .keep .keep (.push false) .keep .keep .keep
    | 5, _ =>
      if (top 3).isNone then go 2 .keep .keep .keep .keep .keep .keep
      else go 5 .keep .keep (.push true) .pop .keep .keep
    | 7, _ =>
      match top 4 with
      | some b => go 7 .keep (.push b) .keep .keep .pop .keep
      | none => go 8 .keep (.push false) .keep .keep .keep .keep
    | 8, _ =>
      if (top 5).isNone then go 10 .keep .keep .keep .keep .keep .keep
      else go 8 .keep (.push true) .keep .keep .keep .pop
    | 10, _ => none
    | _, _ => fail

private def regs {α : Type} (i o d t r a : α) : Fin 6 → α := ![i,o,d,t,r,a]

private def frame (q : Fin 11) (i o d t r a : Word) : Frame machine :=
  ⟨q, regs i o d t r a⟩

private theorem step {q q' : Fin 11} {i o d t r a : Word} {I O D T R A : StackOp}
    (h : machine.action q (fun j => (regs i o d t r a j).head?) = some (q',regs I O D T R A)) :
    StackSteps machine (frame q i o d t r a) 1
      (frame q' (I.apply i) (O.apply o) (D.apply d) (T.apply t) (R.apply r) (A.apply a)) := by
  apply StackSteps.cons h
  have e : (fun j => (regs I O D T R A j).apply (regs i o d t r a j)) =
      regs (I.apply i) (O.apply o) (D.apply d) (T.apply t) (R.apply r) (A.apply a) := by
    funext j
    fin_cases j <;> rfl
  exact (congrArg (fun v : Fin 6 → Word => (⟨q',v⟩ : Frame machine)) e).symm ▸ .nil _

private theorem load (digits tail acc : Word) :
    StackSteps machine (frame 0 (StackLookup.field digits++tail) [] acc [] [] []) (2*digits.length+1)
      (frame 2 tail [] (digits.reverse++acc) [] [] []) := by
  induction digits generalizing acc with
  | nil => exact step (I := .pop) (O := .keep) (D := .keep) (T := .keep) (R := .keep) (A := .keep) rfl
  | cons b bs ih =>
    have a := step (q := 0) (q' := 1) (i := true::b::(StackLookup.field bs++tail))
      (o := []) (d := acc) (t := []) (r := []) (a := [])
      (I := .pop) (O := .keep) (D := .keep) (T := .keep) (R := .keep) (A := .keep) rfl
    have b' := step (q := 1) (q' := 0) (i := b::(StackLookup.field bs++tail))
      (o := []) (d := acc) (t := []) (r := []) (a := [])
      (I := .pop) (O := .keep) (D := .push b) (T := .keep) (R := .keep) (A := .keep) rfl
    have run := a.trans (b'.trans (ih (b::acc)))
    have time : 1+(1+(2*bs.length+1)) = 2*(b::bs).length+1 := by simp; omega
    rw [time] at run
    simpa [StackLookup.field,List.reverse_cons,List.append_assoc] using run

private theorem recover (i d tmp r a : Word) :
    StackSteps machine (frame 5 i [] d tmp r a) (tmp.length+1)
      (frame 2 i [] (List.replicate tmp.length true++d) [] r a) := by
  induction tmp generalizing d with
  | nil => exact step (I := .keep) (O := .keep) (D := .keep) (T := .keep) (R := .keep) (A := .keep) rfl
  | cons b bs ih =>
    have h := step (q := 5) (q' := 5) (i := i) (o := []) (d := d) (t := b::bs) (r := r) (a := a)
      (I := .keep) (O := .keep) (D := .push true) (T := .pop) (R := .keep) (A := .keep) rfl
    simpa [List.replicate_succ',List.append_assoc,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using
      h.trans (ih (true::d))

private theorem decrement (i d tmp r a : Word) :
    let res := subtractOne d
    ∃ t ≤ 2*d.length+tmp.length+3, StackSteps machine (frame 3 i [] d tmp r a) t
      (if res.1 then frame 6 i [] [] (List.replicate d.length true++tmp) r a
       else frame 2 i [] (List.replicate tmp.length true++res.2) [] r (true::a)) := by
  induction d generalizing tmp with
  | nil =>
    exact ⟨1,by simp,step (I := .keep) (O := .keep) (D := .keep) (T := .keep) (R := .keep) (A := .keep) rfl⟩
  | cons b ds ih =>
    cases b
    · have h := step (q := 3) (q' := 3) (i := i) (o := []) (d := false::ds) (t := tmp) (r := r) (a := a)
        (I := .keep) (O := .keep) (D := .pop) (T := .push true) (R := .keep) (A := .keep) rfl
      cases e : subtractOne ds with
      | mk u rest =>
        obtain ⟨t,ht,hr⟩ := ih (true::tmp)
        simp only [e] at hr
        refine ⟨1+t,by simp only [List.length_cons] at *; omega,?_⟩
        cases u
        · simpa [subtractOne,e,List.replicate_succ',List.append_assoc] using h.trans hr
        · simpa [subtractOne,e,List.replicate_succ',List.append_assoc] using h.trans hr
    · have a₀ := step (q := 3) (q' := 4) (i := i) (o := []) (d := true::ds) (t := tmp) (r := r) (a := a)
        (I := .keep) (O := .keep) (D := .pop) (T := .keep) (R := .keep) (A := .push true) rfl
      have a₁ := step (q := 4) (q' := 5) (i := i) (o := []) (d := ds) (t := tmp) (r := r) (a := true::a)
        (I := .keep) (O := .keep) (D := .push false) (T := .keep) (R := .keep) (A := .keep) rfl
      exact ⟨1+(1+(tmp.length+1)),by simp; omega,a₀.trans (a₁.trans (recover i (false::ds) tmp r (true::a)))⟩

private theorem payWord (d tmp r a o : Word) :
    machine.Runs (frame 8 [] o d tmp r a) (a.length+2) (List.replicate a.length true++o) := by
  induction a generalizing o with
  | nil =>
    have h := step (q := 8) (q' := 10) (i := []) (o := o) (d := d) (t := tmp) (r := r) (a := [])
      (I := .keep) (O := .keep) (D := .keep) (T := .keep) (R := .keep) (A := .keep) rfl
    exact h.run (Machine.Runs.halt (s := frame 10 [] o d tmp r []) rfl)
  | cons b bs ih =>
    have h := step (q := 8) (q' := 8) (i := []) (o := o) (d := d) (t := tmp) (r := r) (a := b::bs)
      (I := .keep) (O := .push true) (D := .keep) (T := .keep) (R := .keep) (A := .pop) rfl
    simpa [List.replicate_succ',List.append_assoc,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using h.run (ih (true::o))

private theorem outputWord (d tmp rev a o : Word) :
    machine.Runs (frame 7 [] o d tmp rev a) (rev.length+a.length+3)
      (List.replicate a.length true++false::(rev.reverse++o)) := by
  induction rev generalizing o with
  | nil =>
    have h := step (q := 7) (q' := 8) (i := []) (o := o) (d := d) (t := tmp) (r := []) (a := a)
      (I := .keep) (O := .push false) (D := .keep) (T := .keep) (R := .keep) (A := .keep) rfl
    simpa [Nat.add_left_comm,Nat.add_comm,Nat.add_assoc] using h.run (payWord d tmp [] a (false::o))
  | cons b bs ih =>
    have h := step (q := 7) (q' := 7) (i := []) (o := o) (d := d) (t := tmp) (r := b::bs) (a := a)
      (I := .keep) (O := .push b) (D := .keep) (T := .keep) (R := .pop) (A := .keep) rfl
    simpa [List.reverse_cons,List.append_assoc,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using h.run (ih (b::o))

private theorem copyWord (i d tmp rev a : Word) :
    machine.Runs (frame 6 i [] d tmp rev a) (2*i.length+rev.length+a.length+4)
      (List.replicate a.length true++false::(rev.reverse++i)) := by
  induction i generalizing rev with
  | nil =>
    have h := step (q := 6) (q' := 7) (i := []) (o := []) (d := d) (t := tmp) (r := rev) (a := a)
      (I := .keep) (O := .keep) (D := .keep) (T := .keep) (R := .keep) (A := .keep) rfl
    simpa [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using h.run (outputWord d tmp rev a [])
  | cons b bs ih =>
    have h := step (q := 6) (q' := 6) (i := b::bs) (o := []) (d := d) (t := tmp) (r := rev) (a := a)
      (I := .pop) (O := .keep) (D := .keep) (T := .keep) (R := .push b) (A := .keep) rfl
    have rr := h.run (ih (b::rev))
    have time : 1+(2*bs.length+(b::rev).length+a.length+4) =
        2*(b::bs).length+rev.length+a.length+4 := by simp; omega
    rw [time] at rr
    simpa [List.reverse_cons,List.append_assoc] using rr

private theorem takeEvent (n : Nat) (tail d rev a : Word) :
    StackSteps machine (frame 2 (List.replicate n true++false::tail) [] d [] rev a) (n+1)
      (frame 3 tail [] d [] ((List.replicate n true++[false]).reverse++rev) a) := by
  induction n generalizing rev with
  | zero => exact step (I := .pop) (O := .keep) (D := .keep) (T := .keep) (R := .push false) (A := .keep) rfl
  | succ n ih =>
    have h := step (q := 2) (q' := 2) (i := true::(List.replicate n true++false::tail))
      (o := []) (d := d) (t := []) (r := rev) (a := a)
      (I := .pop) (O := .keep) (D := .keep) (T := .keep) (R := .push true) (A := .keep) rfl
    simpa [List.replicate_succ,List.reverse_cons,List.append_assoc,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using
      h.trans (ih (true::rev))

private theorem run_loop (es : List EventCode) (d rev a : Word) :
    ∃ t ≤ (es.length+1)*(2*d.length+6)+2*(eventWord es).length+rev.length+a.length,
      machine.Runs (frame 2 (eventWord es) [] d [] rev a) t
        (List.replicate (a.length+min (value d) es.length) true++false::(rev.reverse++eventWord es)) := by
  induction es generalizing d rev a with
  | nil =>
    have h := step (q := 2) (q' := 7) (i := []) (o := []) (d := d) (t := []) (r := rev) (a := a)
      (I := .keep) (O := .keep) (D := .keep) (T := .keep) (R := .keep) (A := .keep) rfl
    refine ⟨1+(rev.length+a.length+3),by simp; omega,?_⟩
    simpa [eventWord] using h.run (outputWord d [] rev a [])
  | cons e es ih =>
    let more := eventWord es
    let rev' := (codeWord e).reverse++rev
    have hi : eventWord (e::es) = List.replicate e.val true++false::more := by
      simp [eventWord,codeWord,more,List.append_assoc]
    have h₁ : (eventWord (e::es)).length = e.val+1+more.length := by
      rw [hi]; simp; omega
    have hr' : rev'.length = e.val+1+rev.length := by simp [rev',codeWord]; omega
    have h₂ := takeEvent e.val more d rev a
    rw [← hi] at h₂
    obtain ⟨t,ht,hdec⟩ := decrement more d [] rev' a
    cases eq : subtractOne d with
    | mk under rem =>
      have spec := subtractOne_value d
      rw [eq] at spec
      cases under
      · have hlen : rem.length = d.length := spec.1
        have hval : value rem+1 = value d := by simpa using spec.2.2
        have hcount : a.length+min (value d) (e::es).length =
            (true::a).length+min (value rem) es.length := by
          simp only [List.length_cons,← hval]
          omega
        obtain ⟨s,hs,run⟩ := ih rem rev' (true::a)
        simp only [eq,Bool.false_eq_true,if_false,List.length_nil,Nat.add_zero,List.replicate_zero,
          List.nil_append] at hdec ht
        rw [hcount]
        refine ⟨e.val+1+t+s,?_,?_⟩
        · rw [hlen,hr'] at hs
          have time : ((e::es).length+1)*(2*d.length+6) =
              (es.length+1)*(2*d.length+6)+(2*d.length+6) := by simp only [List.length_cons,Nat.succ_mul]
          rw [time,h₁]
          change s ≤ (es.length+1)*(2*d.length+6)+2*more.length+(e.val+1+rev.length)+a.length+1 at hs
          omega
        · simpa [rev',eventWord,codeWord,List.reverse_append,List.append_assoc] using (h₂.trans hdec).run run
      · have hz := spec.2.1.mp rfl
        simp only [eq,if_true,List.length_nil,Nat.add_zero,List.append_nil] at hdec ht
        have run := copyWord more [] (List.replicate d.length true) rev' a
        refine ⟨e.val+1+t+(2*more.length+rev'.length+a.length+4),?_,?_⟩
        · rw [h₁,hr']
          simp only [List.length_cons,Nat.succ_mul]
          omega
        · simpa [hz,rev',eventWord,codeWord,List.reverse_append,List.append_assoc] using (h₂.trans hdec).run run

private theorem digitsValue (ds : Word) : value ds.reverse = readDigits 0 ds := by
  induction ds using List.reverseRecOn with
  | nil => rfl
  | append_singleton xs b ih =>
    rw [List.reverse_append,List.reverse_singleton,StackCanonical.readDigits_append,← ih]
    change bitNat b + 2*value xs.reverse = 2*value xs.reverse+bitNat b
    omega

def input (digits : Word) (es : List EventCode) : Word :=
  StackLookup.field digits ++ eventWord es

theorem program_runs (digits : Word) (es : List EventCode) :
    ∃ steps ≤ (es.length+1)*(2*digits.length+6)+2*(eventWord es).length+2*digits.length+1,
      (Program.primitive machine).Runs (input digits es) steps
        (cappedEvents es (readDigits 0 digits)) := by
  have start : machine.initial (input digits es) = frame 0 (input digits es) [] [] [] [] [] := by
    apply congrArg (fun st : Fin 6 → Word => (⟨(0 : Fin 11),st⟩ : Frame machine))
    funext j
    fin_cases j <;> rfl
  have hr := load digits (eventWord es) []
  simp only [List.append_nil] at hr
  obtain ⟨t,ht,hs⟩ := run_loop es digits.reverse [] []
  simp only [List.length_reverse,List.length_nil,Nat.add_zero] at ht
  refine ⟨2*digits.length+1+t, by omega,.primitive (start.symm ▸ ?_)⟩
  simpa [cappedEvents,framedEvents,digitsValue] using hr.run hs

#print axioms program_runs

end WidthPaper.ReadTwo.Complete.Budget
