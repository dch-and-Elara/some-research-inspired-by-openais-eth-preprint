import HeaderBank
import ClauseCount

namespace WidthPaper.ReadTwo.Complete.RawStart

set_option autoImplicit false
set_option maxHeartbeats 2800000

open ClauseCount (exitState)
open StackBinaryCounter (value)

private def headerLabel (q : Fin 26) : Fin 32 := ⟨q.val,q.isLt.trans (by decide)⟩
private def countLabel (q : Fin 6) : Fin 32 := ⟨26+q.val,by have := q.isLt; omega⟩

private def bankIndex : Fin 5 → Fin 8 := ![0,1,7,2,3]

private def overBank {α : Type} (base : Fin 5 → α) (reserve : Fin 3 → α) : Fin 8 → α :=
  ![base 0,base 1,base 3,base 4,reserve 0,reserve 1,reserve 2,base 2]

/-- The clause count check is the first body operation. It acts directly
on the register written by header stage three. Registers 5 and 6 keep the
declared variable bound and the budget, respectively. -/
def machine : Machine where
  states := 32
  work := 6
  start := 0
  action q top :=
    if h : q.val < 26 then
      if q.val = 24 then some (countLabel 0,fun _ => .keep)
      else (Field.headerMachine.action ⟨q.val,h⟩ top).map
        (fun (s,op) => (headerLabel s,op))
    else
      let state : Fin 6 := ⟨q.val-26,by have := q.isLt; omega⟩
      (ClauseCount.machine.action state (fun k => top (bankIndex k))).map
        (fun (s,op) => (countLabel s,overBank op (fun _ => .keep)))

def headerFrame (f : Frame Field.headerMachine) : Frame machine :=
  ⟨headerLabel f.state,f.stack⟩

def countFrame (f : Frame ClauseCount.machine) (reserve : Fin 3 → Word) : Frame machine :=
  ⟨countLabel f.state,overBank f.stack reserve⟩

private theorem headerStep {f : Frame Field.headerMachine} {q : Fin 26} {op : Fin 8 → StackOp}
    (h : Field.headerMachine.action f.state (fun k => (f.stack k).head?) = some (q,op)) :
    machine.action (headerFrame f).state (fun k => ((headerFrame f).stack k).head?) =
      some (headerLabel q,op) := by
  have lt : f.state.val < 26 := f.state.isLt
  have ne : f.state.val ≠ 24 := by
    intro eq
    have hf : f.state = (24 : Fin 26) := Fin.ext eq
    rw [hf] at h
    exact Option.noConfusion (show none = some (q,op) from h)
  simp only [machine,headerFrame,headerLabel,lt,dif_pos,ne,if_false]
  exact congrArg (Option.map (fun p : Fin 26 × (Fin 8 → StackOp) => (headerLabel p.1,p.2))) h

private theorem liftHeader {f g : Frame Field.headerMachine} {t : Nat}
    (run : StackSteps Field.headerMachine f t g) :
    StackSteps machine (headerFrame f) t (headerFrame g) := by
  induction run with
  | nil => exact .nil _
  | cons h _ ih => exact .cons (headerStep h) ih

private theorem countStep {f : Frame ClauseCount.machine} {q : Fin 6} {op : Fin 5 → StackOp}
    (reserve : Fin 3 → Word)
    (h : ClauseCount.machine.action f.state (fun k => (f.stack k).head?) = some (q,op)) :
    machine.action (countFrame f reserve).state (fun k => ((countFrame f reserve).stack k).head?) =
      some (countLabel q,overBank op (fun _ => .keep)) := by
  have ne : ¬26+f.state.val < 26 := by omega
  have state : (⟨26+f.state.val-26,by have : f.state.val < 6 := f.state.isLt; omega⟩ : Fin 6) =
      f.state := by apply Fin.ext; simp
  have view : (fun k : Fin 5 => (overBank f.stack reserve (bankIndex k)).head?) =
      (fun k : Fin 5 => (f.stack k).head?) := by
    funext k
    fin_cases k <;> rfl
  simp only [machine,countFrame,countLabel,ne,dite_false,state]
  change (ClauseCount.machine.action f.state (fun k : Fin 5 =>
    (overBank f.stack reserve (bankIndex k)).head?)).map _ = _
  rw [view]
  exact congrArg (Option.map (fun p : Fin 6 × (Fin 5 → StackOp) =>
    (countLabel p.1,overBank p.2 (fun _ => .keep)))) h

private theorem liftCount {f g : Frame ClauseCount.machine} {t : Nat} (reserve : Fin 3 → Word)
    (run : StackSteps ClauseCount.machine f t g) :
    StackSteps machine (countFrame f reserve) t (countFrame g reserve) := by
  induction run with
  | nil => exact .nil _
  | @cons f q op g n h _ ih =>
    apply StackSteps.cons (countStep reserve h)
    have same : (fun k => (overBank op (fun _ => .keep) k).apply (overBank f.stack reserve k)) =
        overBank (fun k => (op k).apply (f.stack k)) reserve := by
      funext k
      fin_cases k <;> rfl
    exact (congrArg (fun st : Fin 8 → Word => (⟨countLabel q,st⟩ : Frame machine)) same).symm ▸ ih

private theorem value_reverse (digits : Word) : value digits.reverse = readDigits 0 digits := by
  induction digits using List.reverseRecOn with
  | nil => rfl
  | append_singleton ds b ih =>
    rw [List.reverse_append,List.reverse_singleton,StackCanonical.readDigits_append,← ih]
    change bitNat b + 2*value ds.reverse = 2*value ds.reverse+bitNat b
    omega

private theorem parseHeader_size {w n budget c body : Word}
    (h : Field.parseHeader w = some (n,budget,c,body)) : c.length ≤ w.length := by
  cases e₀ : readCanonical w with
  | none => simp [Field.parseHeader,e₀] at h
  | some first =>
    obtain ⟨n',s⟩ := first
    cases e₁ : readCanonical s with
    | none => simp [Field.parseHeader,e₀,e₁] at h
    | some second =>
      obtain ⟨budget',r⟩ := second
      cases e₂ : readCanonical r with
      | none => simp [Field.parseHeader,e₀,e₁,e₂] at h
      | some third =>
        obtain ⟨c',body'⟩ := third
        simp [Field.parseHeader,e₀,e₁,e₂] at h
        obtain ⟨rfl,rfl,rfl,rfl⟩ := h
        rw [(readCanonical_exact e₀).2,(readCanonical_exact e₁).2,(readCanonical_exact e₂).2]
        simp only [numberWord,List.length_append,List.length_replicate,List.length_cons,List.length_nil]
        omega

def bodyRegisters (n budget body remaining : Word) (exhausted : Bool) : Frame machine :=
  countFrame (ClauseCount.frame (exitState exhausted) body [] remaining []) ![[],n.reverse,budget.reverse]

/-- From the actual initial stack, either reject a malformed header or
reach the first body dispatch with all of its registers and exhausted flag
characterized, in linear time in the original bit length. -/
theorem raw_header_and_count (w : Word) :
    ∃ t ≤ 17*w.length+31, ∃ g,
      StackSteps machine (machine.initial w) t g ∧
        match Field.parseHeader w with
        | none => g.state.val = 25
        | some (n,budget,c,body) => ∃ exhausted remaining,
          g = bodyRegisters n budget body remaining exhausted ∧
          remaining.length = c.length ∧
          (exhausted = true ↔ readDigits 0 c = 0) ∧
          (exhausted = false → value remaining+1 = readDigits 0 c) := by
  obtain ⟨t,ht,g,hprefix,hg⟩ := Field.header_steps w
  have start : machine.initial w =
      headerFrame (Field.headerFrame 0 (Field.frame 0 w [] [] [] []) (fun _ => [])) := by
    apply congrArg (fun st : Fin 8 → Word => (⟨(0 : Fin 32),st⟩ : Frame machine))
    funext k
    fin_cases k <;> rfl
  have run := start.symm ▸ liftHeader hprefix
  cases e : Field.parseHeader w with
  | none =>
    have hg' : g.state.val = 25 := by simpa only [e] using hg
    exact ⟨t,by omega,headerFrame g,run,hg'⟩
  | some parsed =>
    obtain ⟨n,budget,c,body⟩ := parsed
    simp only [e] at hg
    let reserve : Fin 3 → Word := ![[],n.reverse,budget.reverse]
    let first := ClauseCount.frame 0 body [] c.reverse []
    have countStart : StackSteps machine (headerFrame g) 1 (countFrame first reserve) := by
      rw [hg]
      apply StackSteps.cons (op := fun _ => .keep) (q := countLabel 0) (by rfl)
      exact .nil _
    obtain ⟨s,hs,under,remain,step,width,zero,v⟩ := ClauseCount.checkCount body [] c.reverse
    have hc := parseHeader_size e
    rw [List.length_reverse] at hs width
    rw [value_reverse] at zero v
    refine ⟨t+1+s,by omega,bodyRegisters n budget body remain under,?_ ,under,remain,rfl,width,zero,v⟩
    exact (run.trans countStart).trans (liftCount reserve step)

#print axioms raw_header_and_count
end WidthPaper.ReadTwo.Complete.RawStart
