import Paper7ProgramTape
set_option autoImplicit false

namespace WidthPaper.FinalHard

def fuelWord (fuel : Nat) (w : Word) : Word := List.replicate fuel true ++ false :: w

/-- Stack 0 initially contains the unary clock and input, 1 is the result,
2 holds the clock, and the simulated machine uses stacks 3 and up. -/
def liftStack (m : Machine) (i : Fin (m.work+2)) : Fin (m.work+5) :=
  ⟨i.val+3,by have := i.isLt; omega⟩

def downStack (m : Machine) (i : Fin (m.work+5)) : Option (Fin (m.work+2)) :=
  if h : 3 ≤ i.val then some ⟨i.val-3,by have := i.isLt; omega⟩ else none

@[simp] theorem down_lift (m : Machine) (i : Fin (m.work+2)) :
    downStack m (liftStack m i) = some i := by
  have he : i.val+3-3 = i.val := by omega
  simp [downStack,liftStack,he]

private def phase (m : Machine) (i : Fin 6) : Fin (6+m.states) :=
  ⟨i.val,by have := i.isLt; omega⟩

private def simState (m : Machine) (q : Fin m.states) : Fin (6+m.states) :=
  ⟨6+q.val,by have := q.isLt; omega⟩

private def unaryOp {n : Nat} (i : Fin n) (op : StackOp) (j : Fin n) : StackOp :=
  if j = i then op else .keep

private def twoOps {n : Nat} (i j : Fin n) (a b : StackOp) (t : Fin n) : StackOp :=
  if t = i then a else if t = j then b else .keep

private def queueIn (m : Machine) : Fin (m.work+5) := liftStack m 0
private def queueOut (m : Machine) : Fin (m.work+5) := liftStack m 1

/-- Every simulated step first consumes one clock mark, including the
original machine's halt. Exhaustion writes false before it stops. -/
def timedAction (m : Machine) (q : Fin m.states)
    (top : Fin (m.work+5) → Option Bool) :
    Option (Fin (6+m.states) × (Fin (m.work+5) → StackOp)) :=
  if (top 2).isNone then
    some (phase m 5,unaryOp 1 (.push false))
  else
    match m.action q (top ∘ liftStack m) with
    | none => if top (queueOut m) = some true then
        some (phase m 4,unaryOp (queueOut m) .pop)
      else some (phase m 5,unaryOp 1 (.push false))
    | some (next,ops) =>
      some (simState m next,fun j => if j = 2 then .pop
        else ((downStack m j).map ops).getD .keep)

/-- The finite controller parses the clock, reverses the input twice
through the simulated input bank, and recognises the exact output word. -/
def clocked (m : Machine) : Machine where
  work := m.work+3
  states := 6+m.states
  start := phase m 0
  action q top :=
    if h : 6 ≤ q.val then
      timedAction m ⟨q.val-6,by have := q.isLt;omega⟩ top
    else
      match q.val with
      | 0 =>
        match top 0 with
        | some true => some (phase m 0,twoOps 0 2 .pop (.push true))
        | some false => some (phase m 1,unaryOp 0 .pop)
        | none => some (phase m 5,unaryOp 1 (.push false))
      | 1 =>
        match top 0 with
        | some b => some (phase m 1,twoOps 0 (queueOut m) .pop (.push b))
        | none => some (phase m 2,fun _ => .keep)
      | 2 =>
        match top (queueOut m) with
        | some b => some (phase m 2,twoOps (queueOut m) (queueIn m) .pop (.push b))
        | none => some (simState m m.start,fun _ => .keep)
      | 4 => some (phase m 5,unaryOp 1 (.push (top (queueOut m)).isNone))
      | _ => none

private def tickStacks (m : Machine) (fuel : Nat) (ss : Fin (m.work+2) → Word) :
    Fin (m.work+5) → Word :=
  fun j => if j = 2 then List.replicate fuel true
    else ((downStack m j).map ss).getD []

private def ticking (m : Machine) (f : Frame m) (fuel : Nat) : Frame (clocked m) :=
  ⟨simState m f.state,tickStacks m fuel f.stack⟩

def timedBit (m : Machine) (f : Frame m) (fuel : Nat) : Bool :=
  match m.runBound f fuel with
  | none => false
  | some (_,output) => output == [true]

@[simp] private theorem tick_at (m : Machine) (n : Nat) (s : Fin (m.work+2) → Word)
    (i : Fin (m.work+2)) : tickStacks m n s (liftStack m i) = s i := by
  have hn : liftStack m i ≠ 2 := by
    intro h
    have he := congrArg Fin.val h
    change i.val+3 = 2 at he
    omega
  simp [tickStacks,hn]

private theorem tick_action (m : Machine) (f : Frame m) (n : Nat) :
    (clocked m).action (ticking m f n).state (fun i => ((ticking m f n).stack i).head?) =
      timedAction m f.state (fun i => (tickStacks m n f.stack i).head?) := by
  simp [clocked,ticking,simState]

private theorem tick_next (m : Machine) (f : Frame m)
    (ops : Fin (m.work+2) → StackOp) (n : Nat) :
    (fun j => (if j = 2 then StackOp.pop else ((downStack m j).map ops).getD .keep).apply
        (tickStacks m (n+1) f.stack j)) =
      tickStacks m n (fun j => (ops j).apply (f.stack j)) := by
  funext j
  by_cases h : j = 2
  · simp [h,tickStacks,StackOp.apply,List.replicate_succ]
  · cases ht : downStack m j <;> simp [h,ht,tickStacks,StackOp.apply]

private theorem end_push (m : Machine) (s : Fin (m.work+5) → Word) (b : Bool)
    (hs : s 1 = []) :
    (clocked m).Runs ⟨phase m 5,fun j => (unaryOp 1 (.push b) j).apply (s j)⟩ 1 [b] := by
  have halt : (clocked m).action (phase m 5)
      (fun j => ((unaryOp 1 (.push b) j).apply (s j)).head?) = none := by
    simp [clocked,phase]
  have h := Machine.Runs.halt (M := clocked m)
    (s := ⟨phase m 5,fun j => (unaryOp 1 (.push b) j).apply (s j)⟩) halt
  simpa [unaryOp,StackOp.apply,hs] using h

private theorem tick_clean (m : Machine) (n : Nat) (s : Fin (m.work+2) → Word) :
    tickStacks m n s 1 = [] := by
  rfl

theorem ticking_run (m : Machine) (f : Frame m) (fuel : Nat) :
    ∃ steps ≤ fuel+3, (clocked m).Runs (ticking m f fuel) steps [timedBit m f fuel] := by
  induction fuel generalizing f with
  | zero =>
    have act : (clocked m).action (ticking m f 0).state
        (fun i => ((ticking m f 0).stack i).head?) =
        some (phase m 5,unaryOp 1 (.push false)) := by
      rw [tick_action]
      simp [timedAction,tickStacks]
    exact ⟨2,by omega,Machine.Runs.next act (end_push m
      (tickStacks m 0 f.stack) false (tick_clean m 0 f.stack))⟩
  | succ n ih =>
    let s := tickStacks m (n+1) f.stack
    have hfuel : (s 2).head? = some true := by simp [s,tickStacks,List.replicate_succ]
    have htop : ((fun j => (s j).head?) ∘ liftStack m) = fun i => (f.stack i).head? := by
      funext i
      simp [s]
    cases ha : m.action f.state (fun i => (f.stack i).head?) with
    | some pair =>
      obtain ⟨q,ops⟩ := pair
      let next : Frame m := ⟨q,fun j => (ops j).apply (f.stack j)⟩
      obtain ⟨t,ht,hr⟩ := ih next
      have act : (clocked m).action (ticking m f (n+1)).state
          (fun j => ((ticking m f (n+1)).stack j).head?) =
            some (simState m q,fun j => if j = 2 then .pop
              else ((downStack m j).map ops).getD .keep) := by
        rw [tick_action]
        change timedAction m f.state (fun j => (s j).head?) = _
        simp [timedAction,hfuel,htop,ha]
      have he : timedBit m f (n+1) = timedBit m next n := by
        unfold timedBit
        rw [Machine.runBound,ha]
        change (match (m.runBound next n).map (fun (t,out) => (t+1,out)) with
          | none => false
          | some (_,out) => out == [true]) = _
        cases h : m.runBound next n with
        | none => rfl
        | some a => cases a; rfl
      rw [he]
      refine ⟨t+1,by omega,Machine.Runs.next act ?_⟩
      change (clocked m).Runs ⟨simState m q,
        fun j => (if j = 2 then StackOp.pop else ((downStack m j).map ops).getD .keep).apply
          (tickStacks m (n+1) f.stack j)⟩ t _
      have he' : (⟨simState m q,
          fun j => (if j = 2 then StackOp.pop else ((downStack m j).map ops).getD .keep).apply
            (tickStacks m (n+1) f.stack j)⟩ : Frame (clocked m)) = ticking m next n :=
        congrArg (fun ss : Fin (m.work+5) → Word =>
          (⟨simState m q,ss⟩ : Frame (clocked m))) (tick_next m f ops n)
      exact he'.symm ▸ hr
    | none =>
      let out := f.stack 1
      have ht : (s (queueOut m)).head? = out.head? := by simp [s,queueOut,out]
      have he : timedBit m f (n+1) = (out == [true]) := by
        simp [timedBit,Machine.runBound,ha,out]
      rw [he]
      by_cases hz : out.head? = some true
      · have act : (clocked m).action (ticking m f (n+1)).state
            (fun j => ((ticking m f (n+1)).stack j).head?) =
              some (phase m 4,unaryOp (queueOut m) .pop) := by
          rw [tick_action]
          change timedAction m f.state (fun j => (s j).head?) = _
          simp [timedAction,hfuel,htop,ha,ht,hz]
        let p := fun j => (unaryOp (queueOut m) .pop j).apply (s j)
        have hp : (p (queueOut m)).head?.isNone = (out == [true]) := by
          have eqs : s (queueOut m) = out := by simp [s,queueOut,out]
          have hout : out = true :: out.tail := by
            cases hword : out with
            | nil => simp [hword] at hz
            | cons b tail =>
              rw [hword] at hz
              change some b = some true at hz
              rw [Option.some.inj hz]
              rfl
          rw [show p (queueOut m) = out.tail by simp [p,unaryOp,StackOp.apply,eqs]]
          conv_rhs => rw [hout]
          cases out.tail <;> rfl
        have clean : p 1 = [] := by
          have hn : (1 : Fin (m.work+5)) ≠ queueOut m := by
            intro hh
            have he := congrArg Fin.val hh
            change 1 = 4 at he
            omega
          simp [p,unaryOp,hn,StackOp.apply,s,tick_clean]
        have a4 : (clocked m).action (phase m 4) (fun j => (p j).head?) =
            some (phase m 5,unaryOp 1 (.push (out == [true]))) := by
          simp [clocked,phase,hp]
        exact ⟨3,by omega,Machine.Runs.next act (Machine.Runs.next a4
          (end_push m _ _ clean))⟩
      · have act : (clocked m).action (ticking m f (n+1)).state
            (fun j => ((ticking m f (n+1)).stack j).head?) =
              some (phase m 5,unaryOp 1 (.push false)) := by
          rw [tick_action]
          change timedAction m f.state (fun j => (s j).head?) = _
          simp [timedAction,hfuel,htop,ha,ht,hz]
        have eqs : (out == [true]) = false := by
          apply Bool.eq_false_of_not_eq_true
          intro h
          exact hz (congrArg List.head? (beq_iff_eq.mp h))
        exact ⟨2,by omega,eqs ▸ Machine.Runs.next act
          (end_push m s false (tick_clean m (n+1) f.stack))⟩


private def prepStacks (m : Machine) (src fuel input output : Word) :
    Fin (m.work+5) → Word :=
  fun j => if j=0 then src else if j=2 then fuel else if j=queueIn m then input
    else if j=queueOut m then output else []

private def prepFrame (m : Machine) (pc : Fin 6) (src fuel input output : Word) :
    Frame (clocked m) := ⟨phase m pc,prepStacks m src fuel input output⟩

private theorem queueIn_ne (m : Machine) : queueIn m ≠ 0 ∧ queueIn m ≠ 2 := by
  constructor
  · intro h
    have he := congrArg Fin.val h
    change 3 = 0 at he
    omega
  · intro h
    have he := congrArg Fin.val h
    change 3 = 2 at he
    omega

private theorem queueOut_ne (m : Machine) :
    queueOut m ≠ 0 ∧ queueOut m ≠ 2 ∧ queueOut m ≠ queueIn m := by
  refine ⟨?_,?_,?_⟩
  · intro h
    have he := congrArg Fin.val h
    change 4 = 0 at he
    omega
  · intro h
    have he := congrArg Fin.val h
    change 4 = 2 at he
    omega
  · intro h
    have he := congrArg Fin.val h
    change 4 = 3 at he
    omega

@[simp] private theorem prep_src (m : Machine) (a b c d : Word) :
    prepStacks m a b c d 0 = a := rfl

@[simp] private theorem prep_reverse (m : Machine) (a b c d : Word) :
    prepStacks m a b c d (queueOut m) = d := by
  simp [prepStacks,(queueOut_ne m).1,(queueOut_ne m).2.1,(queueOut_ne m).2.2]

private theorem advance_prep {m : Machine} {q q' : Fin 6} {a b c d a' b' c' d' : Word}
    {ops : Fin (m.work+5) → StackOp} {t : Nat} {out : Word}
    (ha : (clocked m).action (phase m q) (fun i => (prepStacks m a b c d i).head?) =
      some (phase m q',ops))
    (hs : ∀ i, (ops i).apply (prepStacks m a b c d i) = prepStacks m a' b' c' d' i)
    (next : (clocked m).Runs (prepFrame m q' a' b' c' d') t out) :
    (clocked m).Runs (prepFrame m q a b c d) (t+1) out := by
  refine Machine.Runs.next ha ?_
  have h : (⟨phase m q',fun i => (ops i).apply (prepStacks m a b c d i)⟩ : Frame (clocked m)) =
      prepFrame m q' a' b' c' d' :=
    congrArg (fun ss : Fin (m.work+5) → Word =>
      (⟨phase m q',ss⟩ : Frame (clocked m))) (funext hs)
  exact h.symm ▸ next

private theorem start_stack_eq (m : Machine) (n : Nat) (w : Word) :
    prepStacks m [] (List.replicate n true) w [] =
      tickStacks m n (m.initial w).stack := by
  funext i
  by_cases hi : i = 0
  · subst i
    rfl
  by_cases h2 : i = 2
  · subst i
    rfl
  by_cases h3 : 3 ≤ i.val
  · let j : Fin (m.work+2) := ⟨i.val-3,by have := i.isLt; omega⟩
    have he : liftStack m j = i := by
      apply Fin.ext
      change i.val-3+3 = i.val
      omega
    rw [← he,tick_at]
    have hl : liftStack m j ≠ 0 ∧ liftStack m j ≠ 2 := by
      constructor
      · intro h
        have hp := congrArg Fin.val h
        change j.val+3 = 0 at hp
        omega
      · intro h
        have hp := congrArg Fin.val h
        change j.val+3 = 2 at hp
        omega
    have hj : liftStack m j = queueIn m ↔ j.val=0 := by
      change (liftStack m j = liftStack m 0) ↔ j.val=0
      constructor
      · intro h
        have hp := congrArg Fin.val h
        change j.val+3=0+3 at hp
        omega
      · intro h
        exact congrArg (liftStack m) (Fin.ext h)
    simp only [prepStacks,hl.1,hl.2,if_false,hj,Machine.initial]
    split <;> simp
  · have hn (j : Fin (m.work+2)) : i ≠ liftStack m j := by
      intro h
      have hp := congrArg Fin.val h
      change i.val = j.val+3 at hp
      omega
    simp [prepStacks,hi,h2,queueIn,queueOut,hn,tickStacks,downStack,h3]

private theorem finish_reverse {m : Machine} (fuel : Nat) (w : Word) {t : Nat} {out : Word}
    (next : (clocked m).Runs (ticking m (m.initial w) fuel) t out) :
    (clocked m).Runs (prepFrame m 2 [] (List.replicate fuel true) w []) (t+1) out := by
  have act : (clocked m).action (phase m 2)
      (fun i => (prepStacks m [] (List.replicate fuel true) w [] i).head?) =
      some (simState m m.start,fun _ => .keep) := by
    simp [clocked,phase]
  refine Machine.Runs.next act ?_
  change (clocked m).Runs ⟨simState m m.start,prepStacks m [] (List.replicate fuel true) w []⟩ t out
  rw [start_stack_eq]
  exact next

private theorem reverse_back {m : Machine} {fuel : Word} (src dst : Word) {t : Nat} {out : Word}
    (next : (clocked m).Runs (prepFrame m 2 [] fuel (src.reverse ++ dst) []) t out) :
    (clocked m).Runs (prepFrame m 2 [] fuel dst src) (t+src.length) out := by
  induction src generalizing dst with
  | nil => simpa using next
  | cons b bs ih =>
    have hnext : (clocked m).Runs (prepFrame m 2 [] fuel (bs.reverse ++ b :: dst) []) t out := by
      simpa [List.reverse_cons,List.append_assoc] using next
    have act : (clocked m).action (phase m 2)
        (fun i => (prepStacks m [] fuel dst (b::bs) i).head?) =
        some (phase m 2,twoOps (queueOut m) (queueIn m) .pop (.push b)) := by
      simp [clocked,phase]
    have hq := queueIn_ne m
    have ho := queueOut_ne m
    have hh := advance_prep act (show ∀ i, _ from by
      intro i
      by_cases h₀ : i=queueOut m
      · simp [twoOps,h₀,prepStacks,ho.1,ho.2.1,ho.2.2,StackOp.apply]
      by_cases h₁ : i=queueIn m
      · simp [twoOps,h₁,prepStacks,hq.1,hq.2,ho.2.2.symm,StackOp.apply]
      simp [twoOps,h₀,h₁,prepStacks,StackOp.apply])
      (ih (b::dst) hnext)
    simpa [Nat.add_assoc] using hh

private theorem reverse_in {m : Machine} {fuel : Word} (src rev : Word) {t : Nat} {out : Word}
    (next : (clocked m).Runs (prepFrame m 2 [] fuel [] (src.reverse ++ rev)) t out) :
    (clocked m).Runs (prepFrame m 1 src fuel [] rev) (t+1+src.length) out := by
  induction src generalizing rev with
  | nil =>
    have act : (clocked m).action (phase m 1)
        (fun i => (prepStacks m [] fuel [] rev i).head?) =
        some (phase m 2,fun _ => .keep) := by simp [clocked,phase]
    exact Machine.Runs.next act next
  | cons b bs ih =>
    have hnext : (clocked m).Runs (prepFrame m 2 [] fuel [] (bs.reverse ++ b :: rev)) t out := by
      simpa [List.reverse_cons,List.append_assoc] using next
    have act : (clocked m).action (phase m 1)
        (fun i => (prepStacks m (b::bs) fuel [] rev i).head?) =
        some (phase m 1,twoOps 0 (queueOut m) .pop (.push b)) := by simp [clocked,phase]
    have ho := queueOut_ne m
    have hh := advance_prep act (show ∀ i, _ from by
      intro i
      by_cases h₀ : i=0
      · simp [twoOps,h₀,StackOp.apply]
      by_cases h₁ : i=queueOut m
      · simp [twoOps,h₁,prepStacks,ho.1,ho.2.1,ho.2.2,StackOp.apply]
      simp [twoOps,h₀,h₁,prepStacks,StackOp.apply])
      (ih (b::rev) hnext)
    simpa [Nat.add_assoc] using hh

private theorem read_clock {m : Machine} (n : Nat) (w fuel : Word) {t : Nat} {out : Word}
    (next : (clocked m).Runs (prepFrame m 1 w (List.replicate n true ++ fuel) [] []) t out) :
    (clocked m).Runs (prepFrame m 0 (fuelWord n w) fuel [] []) (t+1+n) out := by
  induction n generalizing fuel with
  | zero =>
    have act : (clocked m).action (phase m 0)
        (fun i => (prepStacks m (false::w) fuel [] [] i).head?) =
        some (phase m 1,unaryOp 0 .pop) := by simp [clocked,phase]
    exact advance_prep act (by intro i; by_cases h : i=0 <;>
      simp [h,unaryOp,prepStacks,StackOp.apply,fuelWord]) next
  | succ n ih =>
    have he : List.replicate (n+1) true ++ fuel = List.replicate n true ++ true :: fuel := by
      rw [List.replicate_succ',List.append_assoc]
      rfl
    rw [he] at next
    have act : (clocked m).action (phase m 0)
        (fun i => (prepStacks m (true::fuelWord n w) fuel [] [] i).head?) =
        some (phase m 0,twoOps 0 2 .pop (.push true)) := by simp [clocked,phase]
    have hh := advance_prep act (show ∀ i, _ from by
      intro i
      by_cases h₀ : i=0
      · simp [twoOps,h₀,StackOp.apply]
      by_cases h₂ : i=2
      · subst i
        rfl
      simp [twoOps,h₀,h₂,prepStacks,StackOp.apply]) (ih (true::fuel) next)
    simpa [fuelWord,List.replicate_succ,Nat.add_assoc] using hh

/-- The actual program runs in at most two passes over the input and
two steps per unary clock symbol, and always prints exactly one bit. -/
theorem clocked_run (m : Machine) (w : Word) (fuel : Nat) :
    ∃ t ≤ 2*fuel+2*w.length+6,
      (Program.primitive (clocked m)).Runs (fuelWord fuel w) t
        [timedBit m (m.initial w) fuel] := by
  obtain ⟨t,ht,h⟩ := ticking_run m (m.initial w) fuel
  have hs := finish_reverse fuel w h
  have hr := reverse_back (fuel := List.replicate fuel true) w.reverse [] (by
    simpa only [List.reverse_reverse,List.append_nil] using hs)
  have hi := reverse_in (fuel := List.replicate fuel true) w [] (by simpa only [List.append_nil] using hr)
  have hf := read_clock fuel w [] (by simpa only [List.append_nil] using hi)
  have he : (clocked m).initial (fuelWord fuel w) = prepFrame m 0 (fuelWord fuel w) [] [] [] := by
    unfold Machine.initial prepFrame
    congr 1
    funext i
    by_cases h0 : i=0
    · simp [h0]
    · simp [prepStacks,h0]
  refine ⟨_,?_,.primitive (he.symm ▸ hf)⟩
  rw [List.length_reverse]
  omega

theorem clocked_program_accepts (p : Program) (w : Word) (fuel : Nat) :
    let m := p.flatten
    let b := timedBit m (m.initial w) fuel
    (∃ t ≤ 2*fuel+2*w.length+6, (Program.primitive (clocked m)).Runs (fuelWord fuel w) t [b]) ∧
    (b = true ↔ ∃ t ≤ fuel+p.switches, p.Runs w t [true]) := by
  dsimp only
  refine ⟨clocked_run _ _ _,?_⟩
  unfold timedBit
  cases hr : p.flatten.runBound (p.flatten.initial w) fuel with
  | none =>
    constructor
    · intro h
      contradiction
    · rintro ⟨t,ht,h⟩
      obtain ⟨u,hu,h⟩ := h.flatten_execution
      have hc := Machine.runBound_complete h (show u ≤ fuel by omega)
      rw [hc] at hr
      contradiction
  | some result =>
    rcases result with ⟨t,out⟩
    obtain ⟨ht,h⟩ := Machine.runBound_sound hr
    simp only [beq_iff_eq]
    constructor
    · intro he
      exact ⟨t+p.switches,by omega,Program.flatten_reverse (he ▸ h)⟩
    · rintro ⟨j,hj,hp⟩
      obtain ⟨u,_,hu⟩ := hp.flatten_execution
      exact (h.unique hu).2

private theorem badClock (m : Machine) (n : Nat) (acc : Word) :
    (clocked m).Runs (prepFrame m 0 (List.replicate n true) acc [] [])
      (n+2) [false] := by
  induction n generalizing acc with
  | zero =>
    have a : (clocked m).action (phase m 0)
        (fun j => (prepStacks m [] acc [] [] j).head?) =
        some (phase m 5,unaryOp 1 (.push false)) := by simp [clocked,phase]
    have h : prepStacks m [] acc [] [] 1 = [] := by
      have h12 : (1 : Fin (m.work+5)) ≠ 2 := by
        intro he
        have hv := congrArg Fin.val he
        change 1 = 2 at hv
        omega
      simp [prepStacks,queueIn,queueOut,liftStack,h12]
    exact Machine.Runs.next a (end_push m _ false h)
  | succ n ih =>
    have a : (clocked m).action (phase m 0)
        (fun j => (prepStacks m (true :: List.replicate n true) acc [] [] j).head?) =
        some (phase m 0,twoOps 0 2 .pop (.push true)) := by simp [clocked,phase]
    have h := advance_prep a (show ∀ j, _ from by
      intro j
      by_cases h₀ : j=0
      · simp [twoOps,h₀,StackOp.apply]
      by_cases h₂ : j=2
      · subst j
        rfl
      simp [twoOps,h₀,h₂,prepStacks,StackOp.apply]) (ih (true::acc))
    simpa [List.replicate_succ,Nat.add_right_comm] using h

private theorem clockSplit (w : Word) :
    (∃ n, w = List.replicate n true) ∨ (∃ n rest, w = fuelWord n rest) := by
  induction w with
  | nil => exact Or.inl ⟨0,rfl⟩
  | cons b rest ih =>
    cases b
    · exact Or.inr ⟨0,rest,rfl⟩
    · rcases ih with ⟨n,hn⟩ | ⟨n,ss,hn⟩
      · exact Or.inl ⟨n+1,congrArg (true :: ·) hn⟩
      · exact Or.inr ⟨n+1,ss,congrArg (true :: ·) hn⟩

/-- Every raw word terminates. Missing the clock delimiter yields rejection. -/
theorem clocked_total (m : Machine) (w : Word) :
    ∃ t ≤ 6*(w.length+1), ∃ b : Bool, (clocked m).Runs ((clocked m).initial w) t [b] := by
  have start (w : Word) : (clocked m).initial w = prepFrame m 0 w [] [] [] := by
    unfold Machine.initial prepFrame
    congr 1
    funext i
    by_cases hi : i=0 <;> simp [prepStacks,hi]
  rcases clockSplit w with ⟨n,rfl⟩ | ⟨n,tail,rfl⟩
  · exact ⟨n+2,by simp; omega,false,(start _).symm ▸ badClock m n []⟩
  · obtain ⟨t,ht,hr⟩ := clocked_run m tail n
    cases hr with
    | primitive hr =>
      refine ⟨t,?_,_,hr⟩
      simp [fuelWord]
      omega

end WidthPaper.FinalHard

#print axioms WidthPaper.FinalHard.ticking_run
#print axioms WidthPaper.FinalHard.clocked_run
#print axioms WidthPaper.FinalHard.clocked_program_accepts
#print axioms WidthPaper.FinalHard.clocked_total

