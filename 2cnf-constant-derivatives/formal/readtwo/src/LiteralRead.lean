import FieldCore
import RangeRestore

namespace WidthPaper.ReadTwo.Complete.LiteralRead

open StackLookup (regs)
open StackBinaryCounter (value)

set_option autoImplicit false
set_option maxHeartbeats 3000000

private def fieldLabel (q : Fin 8) : Fin 16 := ⟨1+q.val,by have := q.isLt; omega⟩
private def rangeLabel (q : Fin 6) : Fin 16 := ⟨9+q.val,by have := q.isLt; omega⟩

private def fieldReg (k : Fin 5) : Fin 7 := ⟨k.val,k.isLt.trans (by decide)⟩
private def rangeReg : Fin 6 → Fin 7 := ![0,4,3,5,1,2]

private def fieldBank {α : Type} (r : Fin 5 → α) (bound sign : α) : Fin 7 → α :=
  ![r 0,r 1,r 2,r 3,r 4,bound,sign]

private def rangeBank {α : Type} (r : Fin 6 → α) (sign : α) : Fin 7 → α :=
  ![r 0,r 4,r 5,r 2,r 1,r 3,sign]

/-- Read a sign bit and a canonical ID, then check it against the saved
LSB-first bound. Return the sign, both orders of the digits and the
unread suffix. The bound is available for the next literal. -/
def machine : Machine where
  work := 5
  states := 16
  start := 0
  action q top :=
    if q.val = 0 then
      match top 0 with
      | none => some ((15 : Fin 16),fun _ => .keep)
      | some b => some (fieldLabel 0, ![.pop,.keep,.keep,.keep,.keep,.keep,.push b])
    else if h : q.val < 7 then
      let s : Fin 8 := ⟨q.val-1,by omega⟩
      (Field.machine.action s (fun k => top (fieldReg k))).map
        (fun (s,op) => (fieldLabel s,fieldBank op .keep .keep))
    else if q.val = 7 then
      match top 1 with
      | none => some (rangeLabel 0,fun _ => .keep)
      | some b => some (q,![.keep,.pop,.keep,.push b,.keep,.keep,.keep])
    else if h : 9 ≤ q.val ∧ q.val < 15 then
      let s : Fin 6 := ⟨q.val-9,by omega⟩
      (RangeRestore.machine.action s (fun k => top (rangeReg k))).map
        (fun (s,op) => (rangeLabel s,rangeBank op .keep))
    else none

private def readField (f : Frame Field.machine) (bound sign : Word) : Frame machine :=
  ⟨fieldLabel f.state,fieldBank f.stack bound sign⟩

private def checkRange (f : Frame RangeRestore.machine) (sign : Word) : Frame machine :=
  ⟨rangeLabel f.state,rangeBank f.stack sign⟩

private theorem fieldAction {f : Frame Field.machine} {q : Fin 8} {op : Fin 5 → StackOp}
    (bound sign : Word)
    (h : Field.machine.action f.state (fun k => (f.stack k).head?) = some (q,op)) :
    machine.action (readField f bound sign).state (fun k => ((readField f bound sign).stack k).head?) =
      some (fieldLabel q,fieldBank op .keep .keep) := by
  have lt : f.state.val < 6 := by
    by_contra hn
    have hf : f.state.val < 8 := f.state.isLt
    have e : f.state = (6 : Fin 8) ∨ f.state = (7 : Fin 8) := by
      by_cases hc : f.state.val = 6
      · exact Or.inl (Fin.ext hc)
      · exact Or.inr (Fin.ext (by change f.state.val = 7; omega))
    rcases e with e | e <;> rw [e] at h <;> exact Option.noConfusion (show none = some (q,op) from h)
  have nz : 1+f.state.val ≠ 0 := by omega
  have hs : 1+f.state.val < 7 := by omega
  have s : (⟨1+f.state.val-1,by omega⟩ : Fin 8) = f.state := by apply Fin.ext; simp
  simp only [machine,readField,fieldLabel,nz,if_false,hs,dif_pos,s]
  exact congrArg (Option.map (fun p : Fin 8 × (Fin 5 → StackOp) =>
    (fieldLabel p.1,fieldBank p.2 .keep .keep))) h

private theorem liftField {f g : Frame Field.machine} {t : Nat} (bound sign : Word)
    (run : StackSteps Field.machine f t g) :
    StackSteps machine (readField f bound sign) t (readField g bound sign) := by
  induction run with
  | nil => exact .nil _
  | @cons f q op g n h _ ih =>
    apply StackSteps.cons (fieldAction bound sign h)
    have same : (fun k => (fieldBank op .keep .keep k).apply (fieldBank f.stack bound sign k)) =
        fieldBank (fun k => (op k).apply (f.stack k)) bound sign := by
      funext k
      fin_cases k <;> rfl
    exact (congrArg (fun st : Fin 7 → Word => (⟨fieldLabel q,st⟩ : Frame machine)) same).symm ▸ ih

private theorem rangeAction {f : Frame RangeRestore.machine} {q : Fin 6} {op : Fin 6 → StackOp}
    (sign : Word)
    (h : RangeRestore.machine.action f.state (fun k => (f.stack k).head?) = some (q,op)) :
    machine.action (checkRange f sign).state (fun k => ((checkRange f sign).stack k).head?) =
      some (rangeLabel q,rangeBank op .keep) := by
  have nz : 9+f.state.val ≠ 0 := by omega
  have lo : ¬9+f.state.val < 7 := by omega
  have ne : 9+f.state.val ≠ 7 := by omega
  have hi : 9 ≤ 9+f.state.val ∧ 9+f.state.val < 15 := by
    have : f.state.val < 6 := f.state.isLt
    omega
  have s : (⟨9+f.state.val-9,by have : f.state.val < 6 := f.state.isLt; omega⟩ : Fin 6) =
      f.state := by apply Fin.ext; simp
  simp only [machine,checkRange,rangeLabel,nz,if_false,lo,dite_false,ne,hi,s]
  exact congrArg (Option.map (fun p : Fin 6 × (Fin 6 → StackOp) => (rangeLabel p.1,rangeBank p.2 .keep))) h

private theorem liftRange {f g : Frame RangeRestore.machine} {t : Nat} (sign : Word)
    (run : StackSteps RangeRestore.machine f t g) :
    StackSteps machine (checkRange f sign) t (checkRange g sign) := by
  induction run with
  | nil => exact .nil _
  | @cons f q op g n h _ ih =>
    apply StackSteps.cons (rangeAction sign h)
    have same : (fun k => (rangeBank op .keep k).apply (rangeBank f.stack sign k)) =
        rangeBank (fun k => (op k).apply (f.stack k)) sign := by
      funext k
      fin_cases k <;> rfl
    exact (congrArg (fun st : Fin 7 → Word => (⟨rangeLabel q,st⟩ : Frame machine)) same).symm ▸ ih

private theorem flip (tail digits copy rev bound sign : Word) :
    StackSteps machine (readField (Field.frame 6 tail digits [] rev copy) bound sign)
      (digits.length+1) (checkRange (RangeRestore.frame 0 tail copy (digits.reverse++rev) bound [] []) sign) := by
  induction digits generalizing rev with
  | nil => exact StackSteps.cons (q := rangeLabel 0) (op := fun _ => .keep) rfl (.nil _)
  | cons b bs ih =>
    let op : Fin 7 → StackOp := ![.keep,.pop,.keep,.push b,.keep,.keep,.keep]
    have h : StackSteps machine (readField (Field.frame 6 tail (b::bs) [] rev copy) bound sign) 1
        (readField (Field.frame 6 tail bs [] (b::rev) copy) bound sign) := by
      apply StackSteps.cons (q := fieldLabel 6) (op := op) rfl
      have same : (fun k => (op k).apply (fieldBank (regs tail (b::bs) [] rev copy) bound sign k)) =
          fieldBank (regs tail bs [] (b::rev) copy) bound sign := by
        funext k
        fin_cases k <;> rfl
      exact (congrArg (fun st : Fin 7 → Word => (⟨fieldLabel 6,st⟩ : Frame machine)) same).symm ▸ .nil _
    simpa [List.reverse_cons,List.append_assoc,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using
      h.trans (ih (b::rev))

private theorem value_reverse (ds : Word) : value ds.reverse = readDigits 0 ds := by
  induction ds using List.reverseRecOn with
  | nil => rfl
  | append_singleton ps b ih =>
    rw [List.reverse_append,List.reverse_singleton,StackCanonical.readDigits_append,← ih]
    change bitNat b + 2*value ps.reverse = 2*value ps.reverse+bitNat b
    omega

def inputFrame (w bound : Word) : Frame machine :=
  ⟨(0 : Fin 16),fieldBank (regs w [] [] [] []) bound.reverse []⟩

def outputFrame (l : NumLiteral) (tail bound : Word) : Frame machine :=
  checkRange (RangeRestore.frame (RangeRestore.done true) tail l.2 l.2.reverse bound.reverse [] []) [l.1]

theorem readLiteral_steps (w bound : Word) (canonical : StackCanonical.canonical bound = true) :
    ∃ t ≤ 6*w.length+2*bound.length+12, ∃ g,
      StackSteps machine (inputFrame w bound) t g ∧
      match readNumLiteral bound w with
      | none => g.state.val = 15 ∨ g.state.val = 8 ∨ g.state.val = 13
      | some (l,tail) => g = outputFrame l tail bound := by
  cases w with
  | nil =>
    have step : StackSteps machine (inputFrame [] bound) 1
        ⟨(15 : Fin 16),(inputFrame [] bound).stack⟩ :=
      .cons (q := (15 : Fin 16)) (op := fun _ => .keep) rfl (.nil _)
    exact ⟨1,by simp,_,step,Or.inl rfl⟩
  | cons sign w =>
    have start : StackSteps machine (inputFrame (sign::w) bound) 1
        (readField (Field.frame 0 w [] [] [] []) bound.reverse [sign]) := by
      let op : Fin 7 → StackOp := ![.pop,.keep,.keep,.keep,.keep,.keep,.push sign]
      apply StackSteps.cons (q := fieldLabel 0) (op := op) rfl
      have eq : (fun k => (op k).apply ((inputFrame (sign::w) bound).stack k)) =
          (readField (Field.frame 0 w [] [] [] []) bound.reverse [sign]).stack := by
        funext k
        fin_cases k <;> rfl
      change StackSteps machine (⟨fieldLabel 0,fun k => (op k).apply
        ((inputFrame (sign::w) bound).stack k)⟩ : Frame machine) 0 _
      exact (congrArg (fun st : Fin 7 → Word => (⟨fieldLabel 0,st⟩ : Frame machine)) eq).symm ▸ .nil _
    obtain ⟨t,ht,f,run,hf⟩ := Field.decode_steps w
    have lex := start.trans (liftField bound.reverse [sign] run)
    cases e : readCanonical w with
    | none =>
      have fail : f.state = (7 : Fin 8) := by simpa only [e,Field.result] using hf
      have label : (readField f bound.reverse [sign]).state.val = 8 := by
        change 1+f.state.val = 8
        rw [fail]
        rfl
      refine ⟨1+t,by simp; omega,_,lex,?_⟩
      simpa [readNumLiteral,e] using
        (Or.inr (Or.inl label) : _ ∨ _ ∨ (readField f bound.reverse [sign]).state.val = 13)
    | some p =>
      obtain ⟨ds,tail⟩ := p
      have f' : f = Field.frame 6 tail ds [] [] ds := by simpa only [e,Field.result] using hf
      subst f
      have size : ds.length ≤ w.length := by
        rw [(readCanonical_exact e).2,List.length_append]
        simp only [numberWord,List.length_append,List.length_replicate,List.length_cons,List.length_nil]
        omega
      have move : StackSteps machine (readField (Field.frame 6 tail ds [] [] ds) bound.reverse [sign])
          (ds.length+1) (checkRange (RangeRestore.frame 0 tail ds ds.reverse bound.reverse [] []) [sign]) := by
        simpa using flip tail ds ds [] bound.reverse [sign]
      obtain ⟨s,hs,compare⟩ := RangeRestore.compare_steps tail ds ds.reverse bound.reverse
      rw [List.length_reverse,List.length_reverse] at hs
      have test := StackIdRange.less_correct ds bound (readCanonical_exact e).1 canonical
      rw [value_reverse,value_reverse] at compare
      rw [← test] at compare
      have all := (lex.trans move).trans (liftRange [sign] compare)
      refine ⟨1+t+(ds.length+1)+s,by simp; omega,_,all,?_⟩
      cases v : StackIdRange.less (false,false) ds bound <;> simp [readNumLiteral,e,v,outputFrame]
      exact Or.inr (Or.inr rfl)

#print axioms readLiteral_steps
end WidthPaper.ReadTwo.Complete.LiteralRead
