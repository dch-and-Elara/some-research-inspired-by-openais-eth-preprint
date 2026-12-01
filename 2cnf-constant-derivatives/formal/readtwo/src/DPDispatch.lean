import DPBank

set_option exponentiation.threshold 300
set_option maxRecDepth 4000

namespace WidthPaper.ReadTwo.Complete

open StackPriceColumns

set_option autoImplicit false

def cursor (read : EventCode ⊕ (EventCode × Fin 2)) : Fin 792 :=
  match read with
  | .inl e => ⟨2+e.val,by have := e.isLt; omega⟩
  | .inr (e,phase) => ⟨264+2*e.val+phase.val,by have := e.isLt; have := phase.isLt; omega⟩

noncomputable def outputKey (target : Bool) : KeyIndex :=
  Classical.choose (keyAt_surjective (executableKey target true))

theorem outputKey_value (target : Bool) : keyAt (outputKey target) = executableKey target true :=
  Classical.choose_spec (keyAt_surjective (executableKey target true))

def routeEvent (e : EventCode)
    (opt : Option (Fin 2 × (Reg → StackOp))) : Option (Fin 792 × (Reg → StackOp)) :=
  match opt with
  | some (n,op) => some (cursor (.inr (e,n)),op)
  | none => some (cursor (.inl 0),fun _ => .keep)
/-- Start with a unary (capped) budget, then read a stream of constant-size
event codes. The work banks start empty and are carried across every phase.
The finite transition table is parameterized by one fixed output target. -/
noncomputable def dpMachine (target : Bool) : Machine where
  work := 3*(Limit+1)
  states := 792
  start := 0
  action q top :=
    let done (v : Bool) := some ((791 : Fin 792),banks .keep (.push v)
      (fun _ => .keep) (fun _ => .keep) (fun _ => .keep))
    if q.val = 0 then
      some (1,banks .keep .keep (fun _ => .keep) (fun _ => .push false) (fun _ => .keep))
    else if q.val = 1 then
      let col := fun j => StackOp.push (column executableInitial 0 j)
      match top 0 with
      | some true => some (1,banks .pop .keep col (fun _ => .keep) (fun _ => .keep))
      | some false => some (cursor (.inl 0),banks .pop .keep col (fun _ => .keep) (fun _ => .keep))
      | none => done false
    else if h : q.val < 264 then
      let e : EventCode := ⟨q.val-2,by omega⟩
      match top 0 with
      | none =>
        if e.val = 0 then some (788,fun _ => .keep) else done false
      | some true =>
        if h' : e.val+1 < 262 then
          some (cursor (.inl ⟨e.val+1,h'⟩),banks .pop .keep (fun _ => .keep) (fun _ => .keep) (fun _ => .keep))
        else done false
      | some false =>
        some (cursor (.inr (e,0)),banks .pop .keep (fun _ => .keep) (fun _ => .keep) (fun _ => .keep))
    else if h : q.val < 788 then
      let e : EventCode := ⟨(q.val-264)/2,by omega⟩
      let ph : Fin 2 := ⟨(q.val-264)%2,by omega⟩
      routeEvent e ((eventCycle Limit (update (decodeEvent e))).action ph top)
    else if q.val < 791 then
      match top (index 0 (outputKey target)) with
      | some b => some ((if b then 790 else 789),banks .keep .keep
          (fun _ => .pop) (fun _ => .keep) (fun _ => .keep))
      | none => done (q.val = 790)
    else none

noncomputable def phaseFrame (target : Bool) (s : Fin 792) (i o : Word)
    (f : Reg → Word) : Frame (dpMachine target) :=
  ⟨s,dataFrame i o f⟩

theorem phase_action (target : Bool) (e : EventCode) (q : Fin 2) (top : Reg → Option Bool) :
    (dpMachine target).action (cursor (.inr (e,q))) top =
      routeEvent e ((eventCycle Limit (update (decodeEvent e))).action q top) := by
  have hq := q.isLt
  have he := e.isLt
  have hn : 264+2*e.val+q.val ≠ 0 := by omega
  have hn' : 264+2*e.val+q.val ≠ 1 := by omega
  have hb : ¬264+2*e.val+q.val < 264 := by omega
  have hs : 264+2*e.val+q.val < 788 := by omega
  have ha : ((264+2*e.val+q.val-264)/2) = e.val := by omega
  have hb' : ((264+2*e.val+q.val-264)%2) = q.val := by omega
  have qId : (⟨(264+2*e.val+q.val-264)%2,by omega⟩ : Fin 2) = q := Fin.ext hb'
  have eId : (⟨(264+2*e.val+q.val-264)/2,by omega⟩ : EventCode) = e := Fin.ext ha
  simp only [dpMachine,cursor,hn,hn',if_false,dif_neg hb,dif_pos hs,eId,qId]
  exact congrArg (fun code => routeEvent e ((eventCycle Limit (update (decodeEvent code))).action q top)) eId

private theorem in_phase {target : Bool} {e : EventCode} {f g : Frame (eventCycle Limit (update (decodeEvent e)))}
    {t : Nat} (h : StackSteps (eventCycle Limit (update (decodeEvent e))) f t g) (i o : Word) :
    StackSteps (dpMachine target)
      (phaseFrame target (cursor (.inr (e,f.state))) i o f.stack) t
      (phaseFrame target (cursor (.inr (e,g.state))) i o g.stack) := by
  induction h with
  | nil => exact .nil _
  | @cons f q op g t ha _ ih =>
    have hr : (dpMachine target).action (cursor (.inr (e,f.state)))
        (fun j => (dataFrame i o f.stack j).head?) = some (cursor (.inr (e,q)),op) := by
      rw [phase_action]
      have eq := action_ignore_io (decodeEvent e) f.state i o f.stack
      exact congrArg (routeEvent e) (eq.trans ha)
    apply StackSteps.cons hr
    have hk := event_action_keeps_io ha
    have eq := apply_dataFrame i o f.stack op hk.1 hk.2
    exact (congrArg (fun st : Reg → Word =>
      (⟨cursor (.inr (e,q)),st⟩ : Frame (dpMachine target))) eq).symm ▸ ih

theorem one_event (target : Bool) (e : EventCode) (xs : Frontier) (count : Nat) (rest : Word) :
    StackSteps (dpMachine target)
      (phaseFrame target (cursor (.inr (e,0))) rest [] (ready (decodeEvent e) xs count).stack)
      (2*count+1)
      (phaseFrame target (cursor (.inr (e,1))) rest []
        (completed (decodeEvent e) (executableCompress (executableExpand (decodeEvent e) xs)) count).stack) :=
  in_phase (event_cycle_steps (decodeEvent e) xs count) rest []

#print axioms one_event

end WidthPaper.ReadTwo.Complete
