import ReadTwoBinaryCounter
import Mathlib.Tactic

namespace WidthPaper.ReadTwo.Complete.ClauseCount

open StackLookup (regs ops)
open StackBinaryCounter (value subtractOne subtractOne_value)

set_option autoImplicit false

/-- Before each clause, decrement a fixed-width LSB-first copy of the
declared count. Distinct exits preserve the borrow bit in finite control.
The unread body and output are kept during all steps. -/
def machine : Machine where
  work := 3
  states := 6
  start := 0
  action q top :=
    let go (s : Fin 6) (counter temp : StackOp) :=
      some (s,ops .keep .keep counter temp .keep)
    match q.val with
    | 0 =>
      match top 2 with
      | none => go 2 .keep .keep
      | some false => go 0 .pop (.push true)
      | some true => go 1 .pop .keep
    | 1 => go 3 (.push false) .keep
    | 2 => if (top 3).isNone then go 4 .keep .keep else go 2 (.push true) .pop
    | 3 => if (top 3).isNone then go 5 .keep .keep else go 3 (.push true) .pop
    | _ => none

def frame (q : Fin 6) (body kept digits temp : Word) : Frame machine :=
  ⟨q,regs body kept digits temp []⟩

def exitState (borrow : Bool) : Fin 6 := if borrow then 4 else 5

private theorem step {q q' : Fin 6} {i o ds tmp : Word} {a b : StackOp}
    (h : machine.action q (fun j => (regs i o ds tmp [] j).head?) =
      some (q',ops .keep .keep a b .keep)) :
    StackSteps machine (frame q i o ds tmp) 1 (frame q' i o (a.apply ds) (b.apply tmp)) := by
  apply StackSteps.cons h
  have e : (fun k => (ops .keep .keep a b .keep k).apply (regs i o ds tmp [] k)) =
      regs i o (a.apply ds) (b.apply tmp) [] := by
    funext k
    fin_cases k <;> rfl
  exact (congrArg (fun s : Fin 5 → Word => (⟨q',s⟩ : Frame machine)) e).symm ▸ .nil _

private def restoreState (borrow : Bool) : Fin 6 := if borrow then 2 else 3

private theorem restore (borrow : Bool) (i o ds tmp : Word) :
    StackSteps machine (frame (restoreState borrow) i o ds tmp) (tmp.length+1)
      (frame (exitState borrow) i o (List.replicate tmp.length true++ds) []) := by
  induction tmp generalizing ds with
  | nil =>
    apply step (a := .keep) (b := .keep)
    cases borrow <;> rfl
  | cons b bs ih =>
    have h : StackSteps machine (frame (restoreState borrow) i o ds (b::bs)) 1
        (frame (restoreState borrow) i o (true::ds) bs) := by
      apply step (a := .push true) (b := .pop)
      cases borrow <;> rfl
    simpa [List.replicate_succ',List.append_assoc,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]
      using h.trans (ih (true::ds))

private theorem countSteps (i o ds tmp : Word) :
    ∃ t ≤ 2*ds.length+tmp.length+3,
      StackSteps machine (frame 0 i o ds tmp) t
        (frame (exitState (subtractOne ds).1) i o
          (List.replicate tmp.length true++(subtractOne ds).2) []) := by
  induction ds generalizing tmp with
  | nil =>
    have h := step (q := 0) (q' := 2) (i := i) (o := o) (ds := []) (tmp := tmp)
      (a := .keep) (b := .keep) rfl
    exact ⟨1+(tmp.length+1),by simp; omega,h.trans (restore true i o [] tmp)⟩
  | cons d ds ih =>
    cases d
    · have h := step (q := 0) (q' := 0) (i := i) (o := o) (ds := false::ds) (tmp := tmp)
        (a := .pop) (b := .push true) rfl
      obtain ⟨t,ht,run⟩ := ih (true::tmp)
      refine ⟨1+t,by simp at ht ⊢; omega,?_⟩
      cases e : subtractOne ds
      simpa [subtractOne,e,List.replicate_succ',List.append_assoc] using h.trans run
    · have h := step (q := 0) (q' := 1) (i := i) (o := o) (ds := true::ds) (tmp := tmp)
        (a := .pop) (b := .keep) rfl
      have h' := step (q := 1) (q' := 3) (i := i) (o := o) (ds := ds) (tmp := tmp)
        (a := .push false) (b := .keep) rfl
      exact ⟨1+(1+(tmp.length+1)),by simp; omega,
        h.trans (h'.trans (restore false i o (false::ds) tmp))⟩

/-- Zero exactly corresponds to the exhausted-count exit. At a nonzero
count the next iteration receives the same digit width and one less
clause to check. No time bound depends on the represented count. -/
theorem checkCount (body kept digits : Word) :
    ∃ t ≤ 2*digits.length+3, ∃ borrow rest,
      StackSteps machine (frame 0 body kept digits []) t
        (frame (exitState borrow) body kept rest []) ∧
      rest.length = digits.length ∧
      (borrow = true ↔ value digits = 0) ∧
      (borrow = false → value rest+1 = value digits) := by
  obtain ⟨t,ht,run⟩ := countSteps body kept digits []
  obtain ⟨width,under,v⟩ := subtractOne_value digits
  refine ⟨t,by simpa using ht,_,_, ?_,width,under,?_⟩
  · simpa using run
  · intro h
    simpa [h] using v

#print axioms checkCount
end WidthPaper.ReadTwo.Complete.ClauseCount
