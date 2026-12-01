import FieldCore

namespace WidthPaper.ReadTwo.Complete.ClauseArity

open StackLookup (regs ops)

set_option autoImplicit false
set_option maxHeartbeats 2200000

def arity : Word → Option Nat
  | [false] => some 0
  | [true] => some 1
  | [true,false] => some 2
  | _ => none

def readArity (w : Word) : Option (Nat × Word) := do
  let (ds,body) ← readCanonical w
  let k ← arity ds
  pure (k,body)

private def label (q : Fin 8) : Fin 16 := ⟨q.val,q.isLt.trans (by decide)⟩

/-- Reuse the canonical numeral codec, then classify just the three
permitted arity words, consuming both copies of the arity. -/
def machine : Machine where
  work := 3
  states := 16
  start := 0
  action q top :=
    let go (s : Fin 16) (a b : StackOp) := some (s,ops .keep a .keep .keep b)
    let bad := go 7 .keep .keep
    if h : q.val < 6 then
      (Field.machine.action ⟨q.val,by change q.val < 8; omega⟩ top).map (fun (s,op) => (label s,op))
    else match q.val with
      | 6 =>
        match top 1 with
        | none => bad
        | some false => go 8 .pop .keep
        | some true => go 9 .pop .keep
      | 8 => if (top 1).isNone then go 10 .keep .keep else bad
      | 9 =>
        match top 1 with
        | none => go 11 .keep .keep
        | some false => go 15 .pop .keep
        | some true => bad
      | 15 => if (top 1).isNone then go 12 .keep .keep else bad
      | 10 | 11 | 12 =>
        if (top 4).isSome then go q .keep .pop
        else if q.val = 10 then go 13 .keep .keep
        else if q.val = 11 then go 14 .keep .keep
        else none
      | _ => none

def frame (q : Fin 16) (i digits copy : Word) : Frame machine :=
  ⟨q,regs i digits [] [] copy⟩

private def onField (f : Frame Field.machine) : Frame machine := ⟨label f.state,f.stack⟩

private theorem fieldAction {f : Frame Field.machine} {q : Fin 8} {op : Fin 5 → StackOp}
    (h : Field.machine.action f.state (fun k => (f.stack k).head?) = some (q,op)) :
    machine.action (onField f).state (fun k => ((onField f).stack k).head?) = some (label q,op) := by
  have lt : f.state.val < 6 := by
    by_contra hn
    have hf : f.state.val < 8 := f.state.isLt
    have e : f.state = (6 : Fin 8) ∨ f.state = (7 : Fin 8) := by
      by_cases hc : f.state.val = 6
      · exact Or.inl (Fin.ext hc)
      · exact Or.inr (Fin.ext (by change f.state.val = 7; omega))
    rcases e with e | e <;> rw [e] at h <;> exact Option.noConfusion (show none = some (q,op) from h)
  simp only [machine,onField,label,lt,dif_pos]
  exact congrArg (Option.map (fun p : Fin 8 × (Fin 5 → StackOp) => (label p.1,p.2))) h

private theorem liftField {f g : Frame Field.machine} {t : Nat}
    (h : StackSteps Field.machine f t g) :
    StackSteps machine (onField f) t (onField g) := by
  induction h with
  | nil => exact .nil _
  | cons h _ ih => exact .cons (fieldAction h) ih

private theorem step {q q' : Fin 16} {i ds cp : Word} {a b : StackOp}
    (h : machine.action q (fun k => (regs i ds [] [] cp k).head?) =
      some (q',ops .keep a .keep .keep b)) :
    StackSteps machine (frame q i ds cp) 1 (frame q' i (a.apply ds) (b.apply cp)) := by
  apply StackSteps.cons h
  have same : (fun k => (ops .keep a .keep .keep b k).apply (regs i ds [] [] cp k)) =
      regs i (a.apply ds) [] [] (b.apply cp) := by
    funext k
    fin_cases k <;> rfl
  exact (congrArg (fun st : Fin 5 → Word => (⟨q',st⟩ : Frame machine)) same).symm ▸ .nil _

/-- After classification the caller needs a stable state even for arity
two. Label 12 is used only after both copies have been consumed. -/
def readyState (k : Nat) : Fin 16 :=
  if k = 0 then 13 else if k = 1 then 14 else 12

private theorem classify (body ds : Word) :
    ∃ t ≤ 7, ∃ g, StackSteps machine (frame 6 body ds ds) t g ∧
      match arity ds with
      | none => g.state.val = 7
      | some k => g = frame (readyState k) body [] [] := by
  cases ds with
  | nil =>
    exact ⟨1,by decide,_,step (q' := 7) (a := .keep) (b := .keep) rfl,rfl⟩
  | cons b rest =>
    cases b
    · have h := step (q := 6) (q' := 8) (i := body) (ds := false::rest) (cp := false::rest)
        (a := .pop) (b := .keep) rfl
      cases rest with
      | nil =>
        have h' := step (q := 8) (q' := 10) (i := body) (ds := []) (cp := [false])
          (a := .keep) (b := .keep) rfl
        have drop := step (q := 10) (q' := 10) (i := body) (ds := []) (cp := [false])
          (a := .keep) (b := .pop) rfl
        have done := step (q := 10) (q' := 13) (i := body) (ds := []) (cp := [])
          (a := .keep) (b := .keep) rfl
        exact ⟨4,by decide,_,h.trans (h'.trans (drop.trans done)),rfl⟩
      | cons b bs =>
        have bad := step (q := 8) (q' := 7) (i := body) (ds := b::bs) (cp := false::b::bs)
          (a := .keep) (b := .keep) rfl
        exact ⟨2,by decide,_,h.trans bad,rfl⟩
    · have h := step (q := 6) (q' := 9) (i := body) (ds := true::rest) (cp := true::rest)
        (a := .pop) (b := .keep) rfl
      cases rest with
      | nil =>
        have h' := step (q := 9) (q' := 11) (i := body) (ds := []) (cp := [true])
          (a := .keep) (b := .keep) rfl
        have drop := step (q := 11) (q' := 11) (i := body) (ds := []) (cp := [true])
          (a := .keep) (b := .pop) rfl
        have done := step (q := 11) (q' := 14) (i := body) (ds := []) (cp := [])
          (a := .keep) (b := .keep) rfl
        exact ⟨4,by decide,_,h.trans (h'.trans (drop.trans done)),rfl⟩
      | cons bit bits =>
        cases bit
        · have h' := step (q := 9) (q' := 15) (i := body) (ds := false::bits) (cp := true::false::bits)
            (a := .pop) (b := .keep) rfl
          cases bits with
          | nil =>
            have h'' := step (q := 15) (q' := 12) (i := body) (ds := []) (cp := [true,false])
              (a := .keep) (b := .keep) rfl
            have p := step (q := 12) (q' := 12) (i := body) (ds := []) (cp := [true,false])
              (a := .keep) (b := .pop) rfl
            have p' := step (q := 12) (q' := 12) (i := body) (ds := []) (cp := [false])
              (a := .keep) (b := .pop) rfl
            exact ⟨5,by decide,_,h.trans (h'.trans (h''.trans (p.trans p'))),rfl⟩
          | cons b bs =>
            have bad := step (q := 15) (q' := 7) (i := body) (ds := b::bs) (cp := true::false::b::bs)
              (a := .keep) (b := .keep) rfl
            exact ⟨3,by decide,_,h.trans (h'.trans bad),rfl⟩
        · have bad := step (q := 9) (q' := 7) (i := body) (ds := true::bits) (cp := true::true::bits)
            (a := .keep) (b := .keep) rfl
          exact ⟨2,by decide,_,h.trans bad,rfl⟩

theorem readArity_steps (w : Word) :
    ∃ t ≤ 3*w.length+15, ∃ g, StackSteps machine (frame 0 w [] []) t g ∧
      match readArity w with
      | none => g.state.val = 7
      | some (k,body) => g = frame (readyState k) body [] [] := by
  obtain ⟨t,ht,f,h,hf⟩ := Field.decode_steps w
  have run := liftField h
  cases e : readCanonical w with
  | none =>
    have state : f.state = (7 : Fin 8) := by simpa [Field.result,e] using hf
    refine ⟨t,by omega,onField f,run,?_⟩
    simpa only [readArity,e,Option.bind_none] using congrArg Fin.val state
  | some digits =>
    obtain ⟨ds,body⟩ := digits
    have same : f = Field.frame 6 body ds [] [] ds := by simpa [Field.result,e] using hf
    subst f
    obtain ⟨s,hs,g,run',hg⟩ := classify body ds
    refine ⟨t+s,by omega,g,run.trans run',?_⟩
    cases ar : arity ds <;> simpa [readArity,e,ar] using hg

#print axioms readArity_steps
end WidthPaper.ReadTwo.Complete.ClauseArity
