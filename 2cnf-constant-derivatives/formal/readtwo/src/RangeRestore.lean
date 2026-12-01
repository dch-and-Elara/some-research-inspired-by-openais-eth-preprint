import ClauseCount
import ReadTwoIdRange

namespace WidthPaper.ReadTwo.Complete.RangeRestore

open StackBinaryCounter (value)

set_option autoImplicit false
set_option maxHeartbeats 2200000

private def update (lt a b : Bool) : Bool := if a == b then lt else b

/-- LSB-first comparison. Unequal higher bits take precedence. -/
def less (lt : Bool) (a b : Word) : Bool :=
  match a,b with
  | [],[] => lt
  | [],y::ys => less (update lt false y) [] ys
  | x::xs,[] => less (update lt x false) xs []
  | x::xs,y::ys => less (update lt x y) xs ys
termination_by a.length+b.length

theorem less_value (a b : Word) (lt : Bool) :
    less lt a b = true ↔ value a < value b ∨ (value a = value b ∧ lt = true) := by
  induction a generalizing b lt with
  | nil =>
    induction b generalizing lt with
    | nil => simp [less,value]
    | cons y ys ih =>
      rw [less,ih]
      cases y <;> cases lt <;> simp [value,update,bitNat] <;> omega
  | cons x xs ih =>
    cases b with
    | nil =>
      rw [less,ih]
      cases x <;> cases lt <;> simp [value,update,bitNat]
    | cons y ys =>
      rw [less,ih]
      cases x <;> cases y <;> cases lt <;> simp [value,update,bitNat] <;> omega

private def regs {α : Type} (body kept a b ra rb : α) : Fin 6 → α :=
  ![body,kept,a,b,ra,rb]

private def scan (lt : Bool) : Fin 6 := if lt then 1 else 0
private def restore (lt : Bool) : Fin 6 := if lt then 3 else 2
def done (lt : Bool) : Fin 6 := if lt then 5 else 4

private def popTop (b : Option Bool) : StackOp := if b.isSome then .pop else .keep

private def pushTop (b : Option Bool) : StackOp :=
  match b with
  | none => .keep
  | some bit => .push bit

/-- Physically compare arbitrary-width LSB-first words and restore both
words. Neither the unread literal suffix nor the preserved output stack
is accessed. -/
def machine : Machine where
  work := 4
  states := 6
  start := 0
  action q top :=
    let go (s : Fin 6) (a b ra rb : StackOp) :=
      some (s,regs .keep .keep a b ra rb)
    if q.val < 2 then
      let a := top 2
      let b := top 3
      let lt := q.val == 1
      if a.isNone && b.isNone then go (restore lt) .keep .keep .keep .keep
      else go (scan (update lt (a.getD false) (b.getD false)))
        (popTop a) (popTop b) (pushTop a) (pushTop b)
    else if q.val < 4 then
      let a := top 4
      let b := top 5
      if a.isNone && b.isNone then go (done (q.val == 3)) .keep .keep .keep .keep
      else go q (pushTop a) (pushTop b) (popTop a) (popTop b)
    else none

def frame (q : Fin 6) (body kept a b ra rb : Word) : Frame machine :=
  ⟨q,regs body kept a b ra rb⟩

private theorem step {q q' : Fin 6} {body kept a b ra rb : Word} {A B RA RB : StackOp}
    (h : machine.action q (fun k => (regs body kept a b ra rb k).head?) =
      some (q',regs .keep .keep A B RA RB)) :
    StackSteps machine (frame q body kept a b ra rb) 1
      (frame q' body kept (A.apply a) (B.apply b) (RA.apply ra) (RB.apply rb)) := by
  apply StackSteps.cons h
  have same : (fun k => (regs .keep .keep A B RA RB k).apply (regs body kept a b ra rb k)) =
      regs body kept (A.apply a) (B.apply b) (RA.apply ra) (RB.apply rb) := by
    funext k
    fin_cases k <;> rfl
  exact (congrArg (fun st : Fin 6 → Word => (⟨q',st⟩ : Frame machine)) same).symm ▸ .nil _

private theorem rewind (lt : Bool) (body kept a b ra rb : Word) :
    ∃ t ≤ ra.length+rb.length+1,
      StackSteps machine (frame (restore lt) body kept a b ra rb) t
        (frame (done lt) body kept (ra.reverse++a) (rb.reverse++b) [] []) := by
  induction ra generalizing rb a b with
  | nil =>
    induction rb generalizing b with
    | nil =>
      refine ⟨1,by simp,?_⟩
      apply step (A := .keep) (B := .keep) (RA := .keep) (RB := .keep)
      cases lt <;> rfl
    | cons y ys ih =>
      have first : StackSteps machine (frame (restore lt) body kept a b [] (y::ys)) 1
          (frame (restore lt) body kept a (y::b) [] ys) := by
        apply step (A := .keep) (B := .push y) (RA := .keep) (RB := .pop)
        cases lt <;> rfl
      obtain ⟨t,ht,run⟩ := ih (y::b)
      refine ⟨1+t,by simp at ht ⊢; omega,?_⟩
      simpa [List.reverse_cons,List.append_assoc] using first.trans run
  | cons x xs ih =>
    cases rb with
    | nil =>
      have first : StackSteps machine (frame (restore lt) body kept a b (x::xs) []) 1
          (frame (restore lt) body kept (x::a) b xs []) := by
        apply step (A := .push x) (B := .keep) (RA := .pop) (RB := .keep)
        cases lt <;> rfl
      obtain ⟨t,ht,run⟩ := ih (x::a) b []
      refine ⟨1+t,by simp at ht ⊢; omega,?_⟩
      simpa [List.reverse_cons,List.append_assoc] using first.trans run
    | cons y ys =>
      have first : StackSteps machine (frame (restore lt) body kept a b (x::xs) (y::ys)) 1
          (frame (restore lt) body kept (x::a) (y::b) xs ys) := by
        apply step (A := .push x) (B := .push y) (RA := .pop) (RB := .pop)
        cases lt <;> rfl
      obtain ⟨t,ht,run⟩ := ih (x::a) (y::b) ys
      refine ⟨1+t,by simp at ht ⊢; omega,?_⟩
      simpa [List.reverse_cons,List.append_assoc] using first.trans run

private theorem scanWords (lt : Bool) (body kept a b ra rb : Word) :
    ∃ t ≤ 2*(a.length+b.length)+ra.length+rb.length+2,
      StackSteps machine (frame (scan lt) body kept a b ra rb) t
        (frame (done (less lt a b)) body kept (ra.reverse++a) (rb.reverse++b) [] []) := by
  induction a generalizing lt b ra rb with
  | nil =>
    induction b generalizing lt rb with
    | nil =>
      have first : StackSteps machine (frame (scan lt) body kept [] [] ra rb) 1
          (frame (restore lt) body kept [] [] ra rb) := by
        apply step (A := .keep) (B := .keep) (RA := .keep) (RB := .keep)
        cases lt <;> rfl
      obtain ⟨t,ht,run⟩ := rewind lt body kept [] [] ra rb
      exact ⟨1+t,by simp; omega,by simpa only [less] using first.trans run⟩
    | cons y ys ih =>
      have first : StackSteps machine (frame (scan lt) body kept [] (y::ys) ra rb) 1
          (frame (scan (update lt false y)) body kept [] ys ra (y::rb)) := by
        apply step (A := .keep) (B := .pop) (RA := .keep) (RB := .push y)
        cases lt <;> cases y <;> rfl
      obtain ⟨t,ht,run⟩ := ih (update lt false y) (y::rb)
      exact ⟨1+t,by simp at ht ⊢; omega,
        by simpa [less,List.reverse_cons,List.append_assoc] using first.trans run⟩
  | cons x xs ih =>
    cases b with
    | nil =>
      have first : StackSteps machine (frame (scan lt) body kept (x::xs) [] ra rb) 1
          (frame (scan (update lt x false)) body kept xs [] (x::ra) rb) := by
        apply step (A := .pop) (B := .keep) (RA := .push x) (RB := .keep)
        cases lt <;> cases x <;> rfl
      obtain ⟨t,ht,run⟩ := ih (update lt x false) [] (x::ra) rb
      exact ⟨1+t,by simp at ht ⊢; omega,
        by simpa [less,List.reverse_cons,List.append_assoc] using first.trans run⟩
    | cons y ys =>
      have first : StackSteps machine (frame (scan lt) body kept (x::xs) (y::ys) ra rb) 1
          (frame (scan (update lt x y)) body kept xs ys (x::ra) (y::rb)) := by
        apply step (A := .pop) (B := .pop) (RA := .push x) (RB := .push y)
        cases lt <;> cases x <;> cases y <;> rfl
      obtain ⟨t,ht,run⟩ := ih (update lt x y) ys (x::ra) (y::rb)
      exact ⟨1+t,by simp at ht ⊢; omega,
        by simpa [less,List.reverse_cons,List.append_assoc] using first.trans run⟩

theorem compare_steps (body kept a b : Word) :
    ∃ t ≤ 2*(a.length+b.length)+2,
      StackSteps machine (frame 0 body kept a b [] []) t
        (frame (done (decide (value a < value b))) body kept a b [] []) := by
  have h : less false a b = decide (value a < value b) := by
    rw [Bool.eq_iff_iff]
    simpa using less_value a b false
  simpa [scan,h] using scanWords false body kept a b [] []

#print axioms less_value
#print axioms compare_steps
end WidthPaper.ReadTwo.Complete.RangeRestore
