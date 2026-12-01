import Machine

namespace WidthPaper.Emitter

/- Physical composition. As in a finite-control tape switch, the handoff
only changes the control. Stack 2 is the shared wire; stack 1 belongs to
the final output. Each phase has its own disjoint work stack bank. -/
namespace StackSequential

abbrev Physical (L R : Machine) := Fin (1+L.work+R.work+2)

def leftRef (L R : Machine) (i : Fin (L.work+2)) : Physical L R :=
  ⟨if i.val = 0 then 0 else i.val+1, by
    have hi := i.isLt
    split <;> omega⟩

def rightRef (L R : Machine) (i : Fin (R.work+2)) : Physical L R :=
  ⟨if i.val = 0 then 2 else if i.val = 1 then 1 else i.val+L.work+1, by
    have hi := i.isLt
    split
    · omega
    · split <;> omega⟩

def leftBack (L R : Machine) (j : Physical L R) : Option (Fin (L.work+2)) :=
  if j.val = 0 then some ⟨0,by omega⟩
  else if h : 2 ≤ j.val ∧ j.val ≤ L.work+2 then some ⟨j.val-1,by omega⟩
  else none

def rightBack (L R : Machine) (j : Physical L R) : Option (Fin (R.work+2)) :=
  if j.val = 2 then some ⟨0,by omega⟩
  else if j.val = 1 then some ⟨1,by omega⟩
  else if h : L.work+3 ≤ j.val then some ⟨j.val-L.work-1,by have := j.isLt; omega⟩
  else none

@[simp] theorem left_roundtrip (L R : Machine) (i : Fin (L.work+2)) :
    leftBack L R (leftRef L R i) = some i := by
  have hi := i.isLt
  by_cases h : i.val = 0
  · simp [leftBack,leftRef,h]
    exact (Fin.ext h).symm
  · have hz : i.val+1 ≠ 0 := by omega
    have hl : 2 ≤ i.val+1 := by omega
    have hr : i.val+1 ≤ L.work+2 := by omega
    simp [leftBack,leftRef,h,hl,hr]

@[simp] theorem right_roundtrip (L R : Machine) (i : Fin (R.work+2)) :
    rightBack L R (rightRef L R i) = some i := by
  have hi := i.isLt
  by_cases h0 : i.val = 0
  · simp [rightBack,rightRef,h0]
    exact (Fin.ext h0).symm
  by_cases h1 : i.val = 1
  · simp [rightBack,rightRef,h1]
    exact (Fin.ext h1).symm
  have h2 : i.val+L.work+1 ≠ 2 := by omega
  have h4 : L.work+3 ≤ i.val+L.work+1 := by omega
  simp [rightBack,rightRef,h0,h1,h2,h4]
  apply Fin.ext
  change i.val+L.work+1-L.work-1 = i.val
  omega

theorem left_preserves_right (L R : Machine) (i : Fin (R.work+2)) (h0 : i.val ≠ 0) :
    leftBack L R (rightRef L R i) = none := by
  by_cases h1 : i.val = 1
  · simp [leftBack,rightRef,h1]
  · simp [leftBack,rightRef,h0,h1]
    omega

private def leftQ (L R : Machine) (q : Fin L.states) : Fin (L.states+R.states) :=
  ⟨q.val, by have := q.isLt; omega⟩

private def rightQ (L R : Machine) (q : Fin R.states) : Fin (L.states+R.states) :=
  ⟨L.states+q.val, by have := q.isLt; omega⟩

private def liftOp {a b : Nat} (back : Fin b → Option (Fin a))
    (ops : Fin a → StackOp) (j : Fin b) : StackOp :=
  ((back j).map ops).getD .keep

/-- A single primitive transition switches phases and uses the old output
as the new input, at its existing physical stack. -/
def joined (L R : Machine) : Machine where
  work := 1+L.work+R.work
  states := L.states+R.states
  start := leftQ L R L.start
  action q top :=
    if h : q.val < L.states then
      match L.action ⟨q.val,h⟩ (top ∘ leftRef L R) with
      | some (next,ops) => some (leftQ L R next,liftOp (leftBack L R) ops)
      | none => some (rightQ L R R.start, fun _ => .keep)
    else
      (R.action ⟨q.val-L.states,by have := q.isLt; omega⟩ (top ∘ rightRef L R)).map
        (fun (next,ops) => (rightQ L R next,liftOp (rightBack L R) ops))

private theorem action_left (L R : Machine) (q : Fin L.states)
    (top : Physical L R → Option Bool) :
    (joined L R).action (leftQ L R q) top =
      match L.action q (top ∘ leftRef L R) with
      | some (next,ops) => some (leftQ L R next,liftOp (leftBack L R) ops)
      | none => some (rightQ L R R.start, fun _ => .keep) := by
  simp [joined,leftQ,q.isLt]

private theorem action_right (L R : Machine) (q : Fin R.states)
    (top : Physical L R → Option Bool) :
    (joined L R).action (rightQ L R q) top =
      (R.action q (top ∘ rightRef L R)).map
        (fun (next,ops) => (rightQ L R next,liftOp (rightBack L R) ops)) := by
  have hn : ¬ L.states+q.val < L.states := by omega
  simp [joined,rightQ,hn]

private theorem run_right {L R : Machine} {f : Frame R} {t : Nat} {out : Word}
    (h : R.Runs f t out) (stacks : Physical L R → Word)
    (matchRight : ∀ i, stacks (rightRef L R i) = f.stack i) :
    (joined L R).Runs ⟨rightQ L R f.state,stacks⟩ t out := by
  induction h generalizing stacks with
  | @halt f he =>
    have hc : (joined L R).action (rightQ L R f.state) (fun j => (stacks j).head?) = none := by
      rw [action_right]
      simp only [Function.comp_def, matchRight, he, Option.map_none]
    have ho : stacks ⟨1,by omega⟩ = f.stack ⟨1,by omega⟩ :=
      matchRight ⟨1,by omega⟩
    rw [← ho]
    exact .halt hc
  | @next f q op t out he run ih =>
    have hc : (joined L R).action (rightQ L R f.state) (fun j => (stacks j).head?) =
        some (rightQ L R q,liftOp (rightBack L R) op) := by
      rw [action_right]
      simp only [Function.comp_def, matchRight, he, Option.map_some]
    apply Machine.Runs.next hc
    apply ih
    intro j
    simp [liftOp, matchRight]

private theorem run_left {L R : Machine} {f : Frame L} {t u : Nat} {mid out : Word}
    (lrun : L.Runs f t mid) (rrun : R.Runs (R.initial mid) u out)
    (stacks : Physical L R → Word)
    (matchLeft : ∀ i, stacks (leftRef L R i) = f.stack i)
    (fresh : ∀ i : Fin (R.work+2), i.val ≠ 0 → stacks (rightRef L R i) = []) :
    (joined L R).Runs ⟨leftQ L R f.state,stacks⟩ (t+u) out := by
  induction lrun generalizing stacks with
  | @halt f he =>
    have hc : (joined L R).action (leftQ L R f.state) (fun j => (stacks j).head?) =
        some (rightQ L R R.start,fun _ => .keep) := by
      rw [action_left]
      simp only [Function.comp_def, matchLeft, he]
    have hr := run_right (L := L) rrun stacks (by
      intro j
      by_cases h : j.val = 0
      · have hj : j = ⟨0,by omega⟩ := Fin.ext h
        rw [hj]
        exact matchLeft ⟨1,by omega⟩
      · simpa only [Machine.initial,h,if_false] using fresh j h)
    have later := Machine.Runs.next (M := joined L R) (s := ⟨leftQ L R f.state, stacks⟩) hc hr
    simpa only [Nat.add_comm] using later
  | @next f q op t mid he run ih =>
    have hc : (joined L R).action (leftQ L R f.state) (fun j => (stacks j).head?) =
        some (leftQ L R q,liftOp (leftBack L R) op) := by
      rw [action_left]
      simp only [Function.comp_def, matchLeft, he]
    have later := ih rrun (fun j => (liftOp (leftBack L R) op j).apply (stacks j))
      (by intro j; simp [liftOp,matchLeft])
      (by intro j hj; simp [liftOp,left_preserves_right L R j hj,StackOp.apply,fresh j hj])
    have h := Machine.Runs.next (M := joined L R) (s := ⟨leftQ L R f.state, stacks⟩) hc later
    simpa only [Nat.add_right_comm] using h

/-- Actual physical composition on the primitive stack model. Counting the
left halt as the switch gives exactly t+u primitive steps including the final halt. -/
theorem execute {L R : Machine} {input mid out : Word} {t u : Nat}
    (l : L.Runs (L.initial input) t mid) (r : R.Runs (R.initial mid) u out) :
    (joined L R).Runs ((joined L R).initial input) (t+u) out := by
  apply run_left l r
  · intro i
    change (if (leftRef L R i).val = 0 then input else []) = (if i.val = 0 then input else [])
    by_cases h : i.val = 0 <;> simp only [leftRef,h,if_true,if_false,Nat.succ_ne_zero,Nat.add_one]
  · intro i hi
    change (if (rightRef L R i).val = 0 then input else []) = []
    by_cases h : i.val = 1 <;> simp [rightRef,hi,h]

end StackSequential
end WidthPaper.Emitter
