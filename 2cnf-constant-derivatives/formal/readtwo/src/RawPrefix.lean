import RawStart
import ClauseArity

namespace WidthPaper.ReadTwo.Complete.RawPrefix

set_option autoImplicit false
set_option maxHeartbeats 3000000

private def left (q : Fin 32) : Fin 50 := ⟨q.val,q.isLt.trans (by decide)⟩
private def right (q : Fin 16) : Fin 50 := ⟨32+q.val,by have := q.isLt; omega⟩

private def regs {α : Type} (a : Fin 5 → α) (b : Fin 3 → α) : Fin 8 → α :=
  ![a 0,a 1,a 2,a 3,a 4,b 0,b 1,b 2]

private def low (k : Fin 5) : Fin 8 := ⟨k.val,k.isLt.trans (by decide)⟩

/-- Continue a nonempty body by decoding its first arity. An exhausted
counter distinguishes an empty body from trailing bits. -/
def machine : Machine where
  work := 6
  states := 50
  start := 0
  action q top :=
    if h : q.val < 32 then
      if q.val = 30 then
        some ((if (top 0).isNone then 48 else 49),fun _ => .keep)
      else if q.val = 31 then some (right 0,fun _ => .keep)
      else (RawStart.machine.action ⟨q.val,h⟩ top).map (fun (s,op) => (left s,op))
    else if h : q.val < 48 then
      let s : Fin 16 := ⟨q.val-32,by omega⟩
      (ClauseArity.machine.action s (fun k => top (low k))).map
        (fun (s,op) => (right s,regs op (fun _ => .keep)))
    else none

def beforeArity (f : Frame RawStart.machine) : Frame machine := ⟨left f.state,f.stack⟩

def inArity (f : Frame ClauseArity.machine) (bank : Fin 3 → Word) : Frame machine :=
  ⟨right f.state,regs f.stack bank⟩

private theorem initialAction {f : Frame RawStart.machine} {q : Fin 32} {op : Fin 8 → StackOp}
    (h : RawStart.machine.action f.state (fun k => (f.stack k).head?) = some (q,op)) :
    machine.action (beforeArity f).state (fun k => ((beforeArity f).stack k).head?) =
      some (left q,op) := by
  have lt : f.state.val < 32 := f.state.isLt
  have ne₀ : f.state.val ≠ 30 := by
    intro e
    rw [show f.state = (30 : Fin 32) from Fin.ext e] at h
    exact Option.noConfusion (show none = some (q,op) from h)
  have ne₁ : f.state.val ≠ 31 := by
    intro e
    rw [show f.state = (31 : Fin 32) from Fin.ext e] at h
    exact Option.noConfusion (show none = some (q,op) from h)
  simp only [machine,beforeArity,left,lt,dif_pos,ne₀,ne₁,if_false]
  exact congrArg (Option.map (fun p : Fin 32 × (Fin 8 → StackOp) => (left p.1,p.2))) h

private theorem liftInitial {f g : Frame RawStart.machine} {t : Nat}
    (h : StackSteps RawStart.machine f t g) :
    StackSteps machine (beforeArity f) t (beforeArity g) := by
  induction h with
  | nil => exact .nil _
  | cons h _ ih => exact .cons (initialAction h) ih

private theorem arityAction {f : Frame ClauseArity.machine} {q : Fin 16} {op : Fin 5 → StackOp}
    (bank : Fin 3 → Word)
    (h : ClauseArity.machine.action f.state (fun k => (f.stack k).head?) = some (q,op)) :
    machine.action (inArity f bank).state (fun k => ((inArity f bank).stack k).head?) =
      some (right q,regs op (fun _ => .keep)) := by
  have lo : ¬32+f.state.val < 32 := by omega
  have hi : 32+f.state.val < 48 := by have : f.state.val < 16 := f.state.isLt; omega
  have state : (⟨32+f.state.val-32,by have : f.state.val < 16 := f.state.isLt; omega⟩ : Fin 16) =
      f.state := by apply Fin.ext; simp
  have view : (fun k : Fin 5 => (regs f.stack bank (low k)).head?) =
      (fun k : Fin 5 => (f.stack k).head?) := by
    funext k
    fin_cases k <;> rfl
  simp only [machine,inArity,right,lo,dite_false,hi,dif_pos,state]
  change (ClauseArity.machine.action f.state (fun k : Fin 5 =>
    (regs f.stack bank (low k)).head?)).map _ = _
  rw [view]
  exact congrArg (Option.map (fun p : Fin 16 × (Fin 5 → StackOp) =>
    (right p.1,regs p.2 (fun _ => .keep)))) h

private theorem liftArity {f g : Frame ClauseArity.machine} {t : Nat} (bank : Fin 3 → Word)
    (h : StackSteps ClauseArity.machine f t g) :
    StackSteps machine (inArity f bank) t (inArity g bank) := by
  induction h with
  | nil => exact .nil _
  | @cons f q op g n h _ ih =>
    apply StackSteps.cons (arityAction bank h)
    have same : (fun k => (regs op (fun _ => .keep) k).apply (regs f.stack bank k)) =
        regs (fun k => (op k).apply (f.stack k)) bank := by
      funext k
      fin_cases k <;> rfl
    exact (congrArg (fun v : Fin 8 → Word => (⟨right q,v⟩ : Frame machine)) same).symm ▸ ih

private theorem enter (n budget body remaining : Word) :
    StackSteps machine (beforeArity (RawStart.bodyRegisters n budget body remaining false)) 1
      (inArity (ClauseArity.frame 0 body [] []) ![n.reverse,budget.reverse,remaining]) := by
  apply StackSteps.cons (op := fun _ => .keep) (q := right 0) (by rfl)
  exact .nil _

private theorem checkSuffix (n budget body remaining : Word) :
    ∃ g, StackSteps machine (beforeArity (RawStart.bodyRegisters n budget body remaining true)) 1 g ∧
      g.state.val = (if body.isEmpty then 48 else 49) := by
  cases body with
  | nil => exact ⟨_,StackSteps.cons (q := (48 : Fin 50)) (op := fun _ => .keep) rfl (.nil _),rfl⟩
  | cons b w => exact ⟨_,StackSteps.cons (q := (49 : Fin 50)) (op := fun _ => .keep) rfl (.nil _),rfl⟩

private theorem header_suffix_le {w n budget c body : Word}
    (h : Field.parseHeader w = some (n,budget,c,body)) : body.length ≤ w.length := by
  have sub {s a t : Word} (h : readCanonical s = some (a,t)) : t.length ≤ s.length := by
    rw [(readCanonical_exact h).2,List.length_append]
    omega
  cases e₀ : readCanonical w with
  | none => simp [Field.parseHeader,e₀] at h
  | some first =>
    obtain ⟨a,s⟩ := first
    cases e₁ : readCanonical s with
    | none => simp [Field.parseHeader,e₀,e₁] at h
    | some second =>
      obtain ⟨b,r⟩ := second
      cases e₂ : readCanonical r with
      | none => simp [Field.parseHeader,e₀,e₁,e₂] at h
      | some third =>
        obtain ⟨d,v⟩ := third
        simp [Field.parseHeader,e₀,e₁,e₂] at h
        obtain ⟨rfl,rfl,rfl,rfl⟩ := h
        exact (sub e₂).trans ((sub e₁).trans (sub e₀))

/-- From an arbitrary original word this prefix reaches the exact first
arity dispatch or one of the header, empty, trailing or bad arity exits.
The successful nonempty branch provides both saved header fields and the
physical counter for subsequent clauses. -/
theorem initial_dispatch (w : Word) :
    ∃ t ≤ 20*w.length+47, ∃ g, StackSteps machine (machine.initial w) t g ∧
      match Field.parseHeader w with
      | none => g.state.val = 25
      | some (n,budget,c,body) =>
        if readDigits 0 c = 0 then
          g.state.val = (if body.isEmpty then 48 else 49)
        else
          match ClauseArity.readArity body with
          | none => g.state.val = 39
          | some (k,tail) => ∃ remaining,
              g = inArity (ClauseArity.frame (ClauseArity.readyState k) tail [] [])
                ![n.reverse,budget.reverse,remaining] ∧
              remaining.length = c.length ∧ StackBinaryCounter.value remaining+1 = readDigits 0 c := by
  obtain ⟨t,ht,f,run,hf⟩ := RawStart.raw_header_and_count w
  have run' : StackSteps machine (machine.initial w) t (beforeArity f) := liftInitial run
  cases e : Field.parseHeader w with
  | none =>
    have h : f.state.val = 25 := by simpa only [e] using hf
    exact ⟨t,by omega,beforeArity f,run',h⟩
  | some parsed =>
    obtain ⟨n,budget,c,body⟩ := parsed
    have size := header_suffix_le e
    simp only [e] at hf
    obtain ⟨exhausted,remaining,rfl,width,zero,val⟩ := hf
    cases exhausted with
    | true =>
      obtain ⟨g,step,finish⟩ := checkSuffix n budget body remaining
      exact ⟨t+1,by omega,g,run'.trans step,by simpa only [if_pos (zero.mp rfl)] using finish⟩
    | false =>
      obtain ⟨u,hu,g,h,finish⟩ := ClauseArity.readArity_steps body
      let bank : Fin 3 → Word := ![n.reverse,budget.reverse,remaining]
      have all := (run'.trans (enter n budget body remaining)).trans (liftArity bank h)
      have notZero : readDigits 0 c ≠ 0 := by
        intro z
        exact Bool.noConfusion (zero.mpr z)
      refine ⟨t+1+u,by omega,inArity g bank,all,?_⟩
      simp only [if_neg notZero]
      cases ar : ClauseArity.readArity body with
      | none =>
        have hh : g.state.val = 7 := by simpa only [ar] using finish
        change 32+g.state.val = 39
        omega
      | some p =>
        obtain ⟨k,tail⟩ := p
        have hh : g = ClauseArity.frame (ClauseArity.readyState k) tail [] [] := by
          simpa only [ar] using finish
        exact ⟨remaining,congrArg (fun f => inArity f bank) hh,width,val rfl⟩

#print axioms initial_dispatch
end WidthPaper.ReadTwo.Complete.RawPrefix
