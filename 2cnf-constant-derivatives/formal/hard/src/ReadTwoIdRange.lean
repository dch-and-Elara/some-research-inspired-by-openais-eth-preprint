import ReadTwoCanonicalDigits
import ReadTwoStackLookup
import Mathlib.Tactic.FinCases

namespace WidthPaper.ReadTwo.StackIdRange

set_option autoImplicit false
set_option maxHeartbeats 1200000

open StackCanonical
open StackLookup (regs ops)

/-- Compare MSB-first words by length, then by the first differing bit.
The second comparison is needed only if the lengths agree. -/
def less (cmp : Bool × Bool) : Word → Word → Bool
  | [], [] => cmp.1 && cmp.2
  | [], _::_ => true
  | _::_, [] => false
  | a::as, b::bs =>
    less (if cmp.1 then cmp else (a != b, !a)) as bs

private theorem less_same (cmp : Bool × Bool) (a b : Word) (h : a.length = b.length) :
    less cmp a b = (if cmp.1 then cmp.2 else decide (readDigits 0 a < readDigits 0 b)) := by
  obtain ⟨fixed,lt⟩ := cmp
  induction a generalizing b fixed lt with
  | nil =>
    have e : b = [] := List.length_eq_zero_iff.mp h.symm
    subst b
    cases fixed <;> rfl
  | cons x xs ih =>
    cases b with
    | nil => simp at h
    | cons y ys =>
      have hd : xs.length = ys.length := by simpa using h
      rw [less]
      cases fixed
      · by_cases e : x = y
        · subst y
          rw [show (if false then (false, lt) else (x != x, !x)) = (false,!x) by simp]
          rw [ih ys hd false (!x)]
          have eq : (readDigits 0 xs < readDigits 0 ys) ↔
              (readDigits 0 (x::xs) < readDigits 0 (x::ys)) := by
            rw [readDigits_cons,readDigits_cons,hd]
            omega
          cases h : decide (readDigits 0 xs < readDigits 0 ys)
          · exact (decide_eq_false (fun hlt => (of_decide_eq_false h) (eq.mpr hlt))).symm
          · exact (decide_eq_true (eq.mp (of_decide_eq_true h))).symm
        · have hx := readDigits_lt xs
          have hy := readDigits_lt ys
          rw [hd] at hx
          cases x <;> cases y <;> simp at e
          · rw [show (if false then (false, lt) else (false != true, !false)) = (true,true) by rfl,
              ih ys hd true true]
            simp [readDigits_cons,bitNat,hd]
            omega
          · rw [show (if false then (false, lt) else (true != false, !true)) = (true,false) by rfl,
              ih ys hd true false]
            simp [readDigits_cons,bitNat,hd]
            omega
      · exact ih ys hd true lt

private theorem less_short (cmp : Bool × Bool) (a b : Word) (h : a.length < b.length) :
    less cmp a b = true := by
  induction a generalizing b cmp with
  | nil =>
    cases b with
    | nil => simp at h
    | cons b bs => rfl
  | cons a as ih =>
    cases b with
    | nil => simp at h
    | cons b bs =>
      exact ih _ bs (by simpa using h)

private theorem less_long (cmp : Bool × Bool) (a b : Word) (h : b.length < a.length) :
    less cmp a b = false := by
  induction b generalizing a cmp with
  | nil =>
    cases a with
    | nil => simp at h
    | cons a as => rfl
  | cons b bs ih =>
    cases a with
    | nil => simp at h
    | cons a as =>
      exact ih _ as (by simpa using h)

private theorem canonical_lower {a : Word} (h : canonical a = true) (long : 1 < a.length) :
    2^(a.length-1) ≤ readDigits 0 a := by
  cases a with
  | nil => simp at long
  | cons b bs =>
    cases b
    · cases bs with
      | nil => simp at long
      | cons t ts => contradiction
    · rw [readDigits_cons]
      simp [bitNat]

theorem less_correct (a b : Word) (ha : canonical a = true) (hb : canonical b = true) :
    less (false,false) a b = decide (readDigits 0 a < readDigits 0 b) := by
  have nonempty (d : Word) (h : canonical d = true) : 0 < d.length := by
    cases d with
    | nil => contradiction
    | cons c cs => simp
  rcases lt_trichotomy a.length b.length with h | h | h
  · rw [less_short _ _ _ h]
    have hl := canonical_lower hb (by have := nonempty a ha; omega)
    have hx := readDigits_lt a
    have hp := Nat.pow_le_pow_right (show 0 < 2 by decide) (show a.length ≤ b.length-1 by omega)
    exact (decide_eq_true (by omega)).symm
  · simpa using less_same (false,false) a b h
  · rw [less_long _ _ _ h]
    have hl := canonical_lower ha (by have := nonempty b hb; omega)
    have hx := readDigits_lt b
    have hp := Nat.pow_le_pow_right (show 0 < 2 by decide) (show b.length ≤ a.length-1 by omega)
    exact (decide_eq_false (by omega)).symm

private def scanState (cmp : Bool × Bool) : Fin 5 :=
  ⟨cmp.1.toNat*2+cmp.2.toNat,by obtain ⟨a,b⟩ := cmp; cases a <;> cases b <;> decide⟩

/-- A range comparison can consume copies of the ID and of the declared
bound while the untouched suffix remains on the input stack. -/
def machine : Machine where
  work := 3
  states := 5
  start := 0
  action q top :=
    let cmp := (decide (2 ≤ q.val), q.val%2 == 1)
    let done (b : Bool) := some ((4 : Fin 5),ops .keep (.push b) .keep .keep .keep)
    if q.val = 4 then none
    else
      match top 2, top 3 with
      | none, none => done (cmp.1 && cmp.2)
      | none, some _ => done true
      | some _, none => done false
      | some a, some b =>
        some (scanState (if cmp.1 then cmp else (a != b, !a)),ops .keep .keep .pop .pop .keep)

def frame (q : Fin 5) (i o a b : Word) : Frame machine := ⟨q,regs i o a b []⟩

private theorem action_done {q : Fin 5} {i a b : Word} {result : Bool}
    (h : machine.action q (fun j => (regs i [] a b [] j).head?) =
      some ((4 : Fin 5),ops .keep (.push result) .keep .keep .keep)) :
    machine.Runs (frame q i [] a b) 2 [result] := by
  apply Machine.Runs.next h
  have e : (fun j => (ops .keep (.push result) .keep .keep .keep j).apply (regs i [] a b [] j)) =
      regs i [result] a b [] := by
    funext j
    fin_cases j <;> rfl
  have stop : machine.Runs (frame 4 i [result] a b) 1 [result] := .halt rfl
  change machine.Runs (⟨(4 : Fin 5),regs i [result] a b []⟩ : Frame machine) 1 [result] at stop
  exact (congrArg (fun st : Fin 5 → Word => (⟨(4 : Fin 5),st⟩ : Frame machine)) e).symm ▸ stop

theorem stack_compare (i a b : Word) (cmp : Bool × Bool) :
    machine.Runs (frame (scanState cmp) i [] a b) (min a.length b.length+2) [less cmp a b] := by
  induction a generalizing b cmp with
  | nil =>
    cases b <;> obtain ⟨u,v⟩ := cmp <;> cases u <;> cases v <;> exact action_done rfl
  | cons a as ih =>
    cases b with
    | nil => obtain ⟨u,v⟩ := cmp; cases u <;> cases v <;> exact action_done rfl
    | cons b bs =>
      let c := if cmp.1 then cmp else (a != b, !a)
      have action : machine.action (scanState cmp) (fun j => (regs i [] (a::as) (b::bs) [] j).head?) =
          some (scanState c,ops .keep .keep .pop .pop .keep) := by
        obtain ⟨u,v⟩ := cmp
        cases u <;> cases v <;> rfl
      have e : (fun j => (ops .keep .keep .pop .pop .keep j).apply (regs i [] (a::as) (b::bs) [] j)) =
          regs i [] as bs [] := by
        funext j
        fin_cases j <;> rfl
      have step := ih bs c
      change machine.Runs (⟨scanState c,regs i [] as bs []⟩ : Frame machine) _ _ at step
      have hr := Machine.Runs.next (s := frame (scanState cmp) i [] (a::as) (b::bs)) action
        ((congrArg (fun st : Fin 5 → Word => (⟨scanState c,st⟩ : Frame machine)) e).symm ▸ step)
      have time : min as.length bs.length+2+1 = min (a::as).length (b::bs).length+2 := by
        simp only [List.length_cons]
        omega
      rw [time] at hr
      exact hr

theorem stack_compare_canonical (i a b : Word) (ha : canonical a = true) (hb : canonical b = true) :
    machine.Runs (frame (scanState (false,false)) i [] a b) (min a.length b.length+2)
      [decide (readDigits 0 a < readDigits 0 b)] := by
  simpa only [less_correct a b ha hb] using stack_compare i a b (false,false)

#print axioms less_correct
#print axioms stack_compare_canonical
end WidthPaper.ReadTwo.StackIdRange
