import ReadTwoStackLookup
import ReadTwoPair
import Mathlib.Tactic.FinCases

namespace WidthPaper.ReadTwo.StackFinish

open AOracleMachineTime (bitsValue)

private def regs (i o : Word) : Fin 2 → Word := ![i,o]
private def ops (i o : StackOp) : Fin 2 → StackOp := ![i,o]

private theorem regs_apply (a b : StackOp) (i o : Word) :
    (fun j => (ops a b j).apply (regs i o j)) = regs (a.apply i) (b.apply o) := by
  funext j
  fin_cases j <;> rfl

private abbrev machineOn (states : Nat) (start : Fin states)
    (action : Fin states → (Fin 2 → Option Bool) → Option (Fin states × (Fin 2 → StackOp))) :
    Machine := ⟨0,states,start,action⟩

private theorem step {states : Nat} {start : Fin states}
    {action : Fin states → (Fin 2 → Option Bool) → Option (Fin states × (Fin 2 → StackOp))}
    {q q' : Fin states} {i o : Word} {a b : StackOp} {n : Nat} {out : Word}
    (eq : action q (fun j => (regs i o j).head?) = some (q',ops a b))
    (later : (machineOn states start action).Runs ⟨q',regs (a.apply i) (b.apply o)⟩ n out) :
    (machineOn states start action).Runs ⟨q,regs i o⟩ (n+1) out := by
  refine Machine.Runs.next eq ?_
  exact (congrArg (fun st : Fin 2 → Word =>
    (⟨q',st⟩ : Frame (machineOn states start action))) (regs_apply a b i o)).symm ▸ later

private def reverseMachine : Machine where
  work := 0
  states := 1
  start := 0
  action _ top := (top 0).map fun x => (0,ops .pop (.push x))

private theorem reverse_loop (input out : Word) :
    reverseMachine.Runs ⟨(0 : Fin 1),regs input out⟩ (input.length+1) (input.reverse ++ out) := by
  induction input generalizing out with
  | nil => exact .halt rfl
  | cons b bs ih =>
    have h := step (start := (0 : Fin 1)) (action := reverseMachine.action) (q := 0) (q' := 0)
      (i := b::bs) (o := out) (a := .pop) (b := .push b) rfl (ih (b::out))
    simpa [List.reverse_cons,List.append_assoc] using h

private def first : Machine where
  work := 0
  states := 6
  start := 0
  action q top :=
    match q.val with
    | 0 => if top 0 = some true then some (1,ops .pop .keep)
           else some (2,ops .keep (.push true))
    | 1 => (top 0).map fun x => (1,ops .pop (.push x))
    | 2 => some (3,ops .keep (.push false))
    | 3 => some (4,ops .keep (.push false))
    | 4 => some (5,ops .keep (.push true))
    | _ => none

def missing : Word := pairWord [false] [true]

def payload (v : Option Word) : Word := v.getD missing

private theorem first_loop (input out : Word) :
    first.Runs ⟨(1 : Fin 6),regs input out⟩ (input.length+1) (input.reverse ++ out) := by
  induction input generalizing out with
  | nil => exact .halt rfl
  | cons b bs ih =>
    have h := step (start := (0 : Fin 6)) (action := first.action) (q := 1) (q' := 1)
      (i := b::bs) (o := out) (a := .pop) (b := .push b) rfl (ih (b::out))
    simpa [List.reverse_cons,List.append_assoc] using h

private theorem first_found (w : Word) :
    first.Runs (first.initial (true::w)) (w.length+2) w.reverse := by
  have init : first.initial (true::w) = ⟨(0 : Fin 6),regs (true::w) []⟩ := by
    apply congrArg (fun st : Fin 2 → Word => (⟨(0 : Fin 6),st⟩ : Frame first))
    funext j
    fin_cases j <;> rfl
  rw [init]
  have h := step (start := (0 : Fin 6)) (action := first.action) (q := 0) (q' := 1)
    (i := true::w) (o := []) (a := .pop) (b := .keep) rfl (first_loop w [])
  simpa using h

private theorem first_missing :
    first.Runs (first.initial [false]) 5 missing.reverse := by
  have init : first.initial [false] = ⟨(0 : Fin 6),regs [false] []⟩ := by
    apply congrArg (fun st : Fin 2 → Word => (⟨(0 : Fin 6),st⟩ : Frame first))
    funext j
    fin_cases j <;> rfl
  rw [init]
  change first.Runs ⟨(0 : Fin 6),regs [false] []⟩ 5 [true,false,false,true]
  have h5 : first.Runs ⟨(5 : Fin 6),regs [false] [true,false,false,true]⟩ 1
      [true,false,false,true] := .halt rfl
  have h4 := step (start := (0 : Fin 6)) (action := first.action) (q := 4) (q' := 5)
    (i := [false]) (o := [false,false,true]) (a := .keep) (b := .push true) rfl h5
  have h3 := step (start := (0 : Fin 6)) (action := first.action) (q := 3) (q' := 4)
    (i := [false]) (o := [false,true]) (a := .keep) (b := .push false) rfl h4
  have h2 := step (start := (0 : Fin 6)) (action := first.action) (q := 2) (q' := 3)
    (i := [false]) (o := [true]) (a := .keep) (b := .push false) rfl h3
  exact step (start := (0 : Fin 6)) (action := first.action) (q := 0) (q' := 2)
    (i := [false]) (o := []) (a := .keep) (b := .push true) rfl h2

def prepare : Program := .then (.primitive first) (.primitive reverseMachine)

private theorem reverse_initial (w : Word) :
    reverseMachine.Runs (reverseMachine.initial w) (w.length+1) w.reverse := by
  have init : reverseMachine.initial w = ⟨(0 : Fin 1),regs w []⟩ := by
    apply congrArg (fun st : Fin 2 → Word => (⟨(0 : Fin 1),st⟩ : Frame reverseMachine))
    funext j
    fin_cases j <;> rfl
  rw [init]
  simpa using reverse_loop w []

theorem prepare_runs (v : Option Word) :
    ∃ t ≤ 2*(StackLookup.outputWord v).length+9,
      prepare.Runs (StackLookup.outputWord v) t (payload v) := by
  cases v with
  | none =>
    have rev := reverse_initial missing.reverse
    change reverseMachine.Runs (reverseMachine.initial missing.reverse) 5 missing at rev
    exact ⟨11,by decide,.then (.primitive first_missing) (.primitive rev)⟩
  | some w =>
    have rev := reverse_initial w.reverse
    rw [List.length_reverse,List.reverse_reverse] at rev
    exact ⟨w.length+2+1+(w.length+1),by simp [StackLookup.outputWord]; omega,
      .then (.primitive (first_found w)) (.primitive rev)⟩

private def negateMachine : Machine where
  work := 0
  states := 2
  start := 0
  action q top := if q.val = 0 then (top 0).map fun b => (1,ops .pop (.push (!b))) else none

private theorem negate_run (v : Bool) :
    (Program.primitive negateMachine).Runs [v] 2 [!v] := by
  apply Program.Runs.primitive
  have init : negateMachine.initial [v] = ⟨(0 : Fin 2),regs [v] []⟩ := by
    apply congrArg (fun st : Fin 2 → Word => (⟨(0 : Fin 2),st⟩ : Frame negateMachine))
    funext j
    fin_cases j <;> rfl
  rw [init]
  exact step (start := (0 : Fin 2)) (action := negateMachine.action) (q := 0) (q' := 1) (i := [v]) (o := [])
    (a := .pop) (b := .push (!v)) rfl (.halt rfl)

def compare : Program :=
  .then (.then (.primitive Counter.Pair.pack) (.primitive Counter.machine))
    (.primitive negateMachine)

theorem compare_runs (a b : Word) (h : a.length = b.length) :
    compare.Runs (pairWord a b) (7*a.length+10) [decide (bitsValue b ≤ bitsValue a)] := by
  have hr := Program.Runs.then (Counter.Pair.compare_pairWord a b h)
    (negate_run (decide (bitsValue a < bitsValue b)))
  have e : Bool.not (decide (bitsValue a < bitsValue b)) = decide (bitsValue b ≤ bitsValue a) := by
    by_cases h : bitsValue a < bitsValue b
    · simp [h,Nat.not_le.mpr h]
    · simp [h,Nat.le_of_not_gt h]
  have htime : 7*a.length+7+1+2 = 7*a.length+10 := by omega
  rw [htime] at hr
  exact (congrArg (fun bit : Bool => [bit]) e) ▸ hr

def program : Program := .then (.then StackLookup.program prepare) compare

#print axioms prepare_runs
#print axioms compare_runs

end WidthPaper.ReadTwo.StackFinish

