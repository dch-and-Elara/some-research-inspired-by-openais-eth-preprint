import DPDispatch

set_option exponentiation.threshold 300
set_option maxRecDepth 4500
set_option maxHeartbeats 2500000

namespace WidthPaper.ReadTwo.Complete

open StackPriceColumns

set_option autoImplicit false

def instructions (a b : StackOp) : Reg → StackOp :=
  banks a b (fun _ => .keep) (fun _ => .keep) (fun _ => .keep)

private theorem keep_lanes : lanes (fun _ => StackOp.keep) (fun _ => StackOp.keep) (fun _ => StackOp.keep) =
    (fun _ _ => StackOp.keep) := by
  funext j k
  fin_cases j <;> rfl

theorem keep_instructions : instructions .keep .keep = (fun _ => .keep) := by
  funext j
  unfold instructions banks bank
  rw [keep_lanes]
  split <;> simp

theorem dpStep (target : Bool) {s t : Fin 792} {i o : Word} {r : Reg → Word}
    {a b : StackOp} (h : (dpMachine target).action s (fun j => (dataFrame i o r j).head?) =
      some (t,instructions a b)) :
    StackSteps (dpMachine target) (phaseFrame target s i o r) 1
      (phaseFrame target t (a.apply i) (b.apply o) r) := by
  apply StackSteps.cons h
  have eq : (fun j => (instructions a b j).apply (dataFrame i o r j)) =
    dataFrame (a.apply i) (b.apply o) r := by
    funext j
    unfold instructions dataFrame banks bank
    by_cases h₀ : j.val = 0
    · simp [h₀]
    · by_cases h₁ : j.val = 1
      · simp [h₁]
      · simp [h₀,h₁,keep_lanes,StackOp.apply]
  exact (congrArg (fun st : Reg → Word => (⟨t,st⟩ : Frame (dpMachine target))) eq).symm ▸ .nil _

theorem read_code_action (target : Bool) (e : EventCode) (top : Reg → Option Bool) :
    (dpMachine target).action (cursor (.inl e)) top =
    match top 0 with
    | none => if e.val = 0 then some ((788 : Fin 792), fun _ => StackOp.keep)
      else some ((791 : Fin 792),instructions .keep (.push false))
    | some true =>
      if h : e.val+1 < 262 then some (cursor (.inl ⟨e.val+1,h⟩),instructions .pop .keep)
      else some ((791 : Fin 792),instructions .keep (.push false))
    | some false => some (cursor (.inr (e,0)),instructions .pop .keep) := by
  have h0 : 2+e.val ≠ 0 := by omega
  have h1 : 2+e.val ≠ 1 := by omega
  have h2 : 2+e.val < 264 := by have := e.isLt; omega
  have eVal : 2+e.val-2 = e.val := by omega
  simp only [dpMachine,cursor,h0,h1,if_false,dif_pos h2,eVal,instructions]
  cases top 0 with
  | none => rfl
  | some b => cases b <;> rfl
private theorem read_zero (target : Bool) (e : EventCode) (i : Word) (r : Reg → Word) :
    StackSteps (dpMachine target) (phaseFrame target (cursor (.inl e)) (false::i) [] r) 1
      (phaseFrame target (cursor (.inr (e,0))) i [] r) := by
  apply dpStep target (a := .pop) (b := .keep)
  rw [read_code_action]
  rfl

private theorem read_one (target : Bool) (e : EventCode) (h : e.val+1 < 262) (i : Word) (r : Reg → Word) :
    StackSteps (dpMachine target) (phaseFrame target (cursor (.inl e)) (true::i) [] r) 1
      (phaseFrame target (cursor (.inl ⟨e.val+1,h⟩)) i [] r) := by
  apply dpStep target (a := .pop) (b := .keep)
  rw [read_code_action]
  change (if h' : e.val+1 < 262 then _ else _) = _
  rw [dif_pos h]

private theorem read_repeat (target : Bool) (n : Nat) (e : EventCode) (h : e.val+n < 262)
    (i : Word) (r : Reg → Word) :
    StackSteps (dpMachine target)
      (phaseFrame target (cursor (.inl e)) (List.replicate n true++false::i) [] r)
      (n+1) (phaseFrame target (cursor (.inr (⟨e.val+n,h⟩,0))) i [] r) := by
  induction n generalizing e with
  | zero => exact read_zero target e i r
  | succ n ih =>
    have h₀ : e.val+1 < 262 := by omega
    have h₁ : (⟨e.val+1,h₀⟩ : EventCode).val+n < 262 := by change e.val+1+n < 262; omega
    have steps := (read_one target e h₀ (List.replicate n true++false::i) r).trans
      (ih ⟨e.val+1,h₀⟩ h₁)
    have same : (⟨e.val+1+n,h₁⟩ : EventCode) = ⟨e.val+(n+1),h⟩ := Fin.ext (by change e.val+1+n = e.val+(n+1); omega)
    rw [same] at steps
    simpa [List.replicate_succ,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using steps

theorem read_event (target : Bool) (e : EventCode) (i : Word) (r : Reg → Word) :
    StackSteps (dpMachine target)
      (phaseFrame target (cursor (.inl 0)) (codeWord e++i) [] r) (e.val+1)
      (phaseFrame target (cursor (.inr (e,0))) i [] r) := by
  have h : (0 : EventCode).val+e.val < 262 := by change 0+e.val < 262; omega
  have he : (⟨(0 : EventCode).val+e.val,h⟩ : EventCode) = e := Fin.ext (by simp)
  simpa only [he,codeWord,List.append_assoc,List.singleton_append] using read_repeat target e.val 0 h i r

noncomputable def rowBank (xs : Frontier) (count : Nat) : Reg → Word :=
  banks [] [] (fun j => ((List.range count).map (column xs)).map (· j))
    (fun _ => [false]) (fun _ => [])

theorem ready_bank (e : EventCode) (xs : Frontier) (count : Nat) :
    (ready (decodeEvent e) xs count).stack = rowBank xs count := rfl

theorem completed_bank (e : EventCode) (xs : Frontier) (count : Nat) :
    (completed (decodeEvent e) xs count).stack = rowBank xs count := rfl

theorem return_to_reader (target : Bool) (e : EventCode) (xs : Frontier) (count : Nat) (i : Word) :
    StackSteps (dpMachine target)
      (phaseFrame target (cursor (.inr (e,1))) i [] (rowBank xs count)) 1
      (phaseFrame target (cursor (.inl 0)) i [] (rowBank xs count)) := by
  have h : (dpMachine target).action (cursor (.inr (e,1)))
      (fun j => (dataFrame i [] (rowBank xs count) j).head?) =
        some (cursor (.inl 0),instructions .keep .keep) := by
    rw [phase_action,cycleAction_eq]
    have empty : (dataFrame i [] (rowBank xs count) (index 2 0)).head?.isNone = true := by
      unfold rowBank
      rw [dataFrame_banks]
      simp [banks,lanes]
    have test : ((fun j => (dataFrame i [] (rowBank xs count) j).head?) (index 2 0)).isNone = true := empty
    simp only [cycleAction,show (1 : Fin 2).val ≠ 0 by decide,if_false,if_pos test]
    rw [keep_instructions]
    rfl
  exact dpStep target h

def runCharge (es : List EventCode) (count : Nat) : Nat :=
  (eventWord es).length+es.length*(2*count+2)

theorem run_events (target : Bool) (es : List EventCode) (xs : Frontier) (count : Nat) (tail : Word) :
    StackSteps (dpMachine target)
      (phaseFrame target (cursor (.inl 0)) (eventWord es++tail) [] (rowBank xs count))
      (runCharge es count)
      (phaseFrame target (cursor (.inl 0)) tail []
        (rowBank (executableRun (es.map decodeEvent) xs) count)) := by
  induction es generalizing xs with
  | nil =>
    simp only [eventWord,List.flatMap_nil,List.nil_append,executableRun,List.map_nil,runCharge,
      List.length_nil,Nat.zero_mul,Nat.add_zero]
    exact .nil _
  | cons e es ih =>
    let next := executableCompress (executableExpand (decodeEvent e) xs)
    let rest := eventWord es++tail
    have first := read_event target e rest (rowBank xs count)
    have event := one_event target e xs count rest
    rw [ready_bank,completed_bank] at event
    have done := return_to_reader target e next count rest
    have run := first.trans (event.trans (done.trans (ih next)))
    have time : e.val+1+(2*count+1+(1+runCharge es count)) = runCharge (e::es) count := by
      have he : (codeWord e).length = e.val+1 := by simp [codeWord]
      simp only [runCharge,eventWord,List.flatMap_cons,List.length_append,he,List.length_cons,
        Nat.succ_mul]
      omega
    rw [time] at run
    simpa [next,rest,executableRun,eventWord,List.append_assoc] using run

#print axioms read_event
#print axioms run_events
end WidthPaper.ReadTwo.Complete
