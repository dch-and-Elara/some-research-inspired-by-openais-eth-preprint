import ReadTwoStackLookup

namespace WidthPaper.ReadTwo.StackBinaryCounter

open StackLookup (regs ops)

set_option autoImplicit false

/-- Least-significant bit first, with fixed width supplied by the field.
The flag is true exactly when this width underflows. -/
def subtractOne : Word → Bool × Word
  | [] => (true,[])
  | true::tail => (false,false::tail)
  | false::tail => let (borrow, rest) := subtractOne tail; (borrow,true::rest)

def value : Word → Nat
  | [] => 0
  | b::tail => bitNat b + 2*value tail

theorem subtractOne_value (ds : Word) :
    let (borrow, rest) := subtractOne ds
    rest.length = ds.length ∧
      (borrow = true ↔ value ds = 0) ∧
      value rest+1 = value ds + (if borrow then 2^ds.length else 0) := by
  induction ds with
  | nil => decide
  | cons b ds ih =>
    cases b
    · cases e : subtractOne ds with
      | mk under rest =>
        simp only [e] at ih
        cases under <;> simp [subtractOne,e,value,bitNat,pow_succ] at * <;> omega
    · simp [subtractOne,value,bitNat]
      omega

/-- The binary clause counter consumes one per clause. Borrow propagation
pops low zeroes, flips the first one, then restores the low suffix as ones.
Unchanged high bits are never traversed. -/
def machine : Machine where
  work := 3
  states := 5
  start := 0
  action q top :=
    let go (s : Fin 5) (c : StackOp) (d : StackOp) := some (s,ops .keep .keep c d .keep)
    match q.val with
    | 0 =>
      match top 2 with
      | none => go 2 .keep .keep
      | some false => go 0 .pop (.push true)
      | some true => go 1 .pop .keep
    | 1 => go 3 (.push false) .keep
    | 2 | 3 => if (top 3).isNone then go 4 .keep .keep else go q (.push true) .pop
    | _ => none

def frame (q : Fin 5) (input output ds tmp : Word) : Frame machine := ⟨q,regs input output ds tmp []⟩

private theorem step {q q' : Fin 5} {i o ds tmp : Word} {c d : StackOp}
    (h : machine.action q (fun j => (regs i o ds tmp [] j).head?) =
      some (q',ops .keep .keep c d .keep)) :
    StackSteps machine (frame q i o ds tmp) 1 (frame q' i o (c.apply ds) (d.apply tmp)) := by
  apply StackSteps.cons h
  have e : (fun j => (ops .keep .keep c d .keep j).apply (regs i o ds tmp [] j)) =
      regs i o (c.apply ds) (d.apply tmp) [] := by
    funext j
    fin_cases j <;> rfl
  exact (congrArg (fun st : Fin 5 → Word => (⟨q',st⟩ : Frame machine)) e).symm ▸ .nil _

private def restore (borrow : Bool) : Fin 5 := if borrow then 2 else 3

private theorem writeOnes (under : Bool) (i o ds tmp : Word) :
    StackSteps machine (frame (restore under) i o ds tmp) (tmp.length+1)
      (frame 4 i o (List.replicate tmp.length true++ds) []) := by
  induction tmp generalizing ds with
  | nil =>
    apply step (c := .keep) (d := .keep)
    cases under <;> rfl
  | cons t ts ih =>
    have push : StackSteps machine (frame (restore under) i o ds (t::ts)) 1
        (frame (restore under) i o (true::ds) ts) := by
      apply step (c := .push true) (d := .pop)
      cases under <;> rfl
    simpa [List.replicate_succ',List.append_assoc,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using
      push.trans (ih (true::ds))

theorem subtractSteps (i o ds tmp : Word) :
    let (_, rest) := subtractOne ds
    ∃ t ≤ 2*ds.length+tmp.length+3,
      StackSteps machine (frame 0 i o ds tmp) t (frame 4 i o (List.replicate tmp.length true++rest) []) := by
  induction ds generalizing tmp with
  | nil =>
    have step0 := step (q := 0) (q' := 2) (i := i) (o := o) (ds := []) (tmp := tmp)
      (c := .keep) (d := .keep) rfl
    refine ⟨1+(tmp.length+1),by simp; omega,?_⟩
    exact step0.trans (writeOnes true i o [] tmp)
  | cons b ds ih =>
    cases b
    · have step0 := step (q := 0) (q' := 0) (i := i) (o := o) (ds := false::ds) (tmp := tmp)
        (c := .pop) (d := .push true) rfl
      cases e : subtractOne ds with
      | mk under rest =>
        obtain ⟨t,ht,hr⟩ := ih (true::tmp)
        simp only [e] at ht hr
        refine ⟨1+t,by simp; simp at ht; omega,?_⟩
        simpa [subtractOne,e,List.replicate_succ',List.append_assoc] using step0.trans hr
    · have step0 := step (q := 0) (q' := 1) (i := i) (o := o) (ds := true::ds) (tmp := tmp)
        (c := .pop) (d := .keep) rfl
      have step1 := step (q := 1) (q' := 3) (i := i) (o := o) (ds := ds) (tmp := tmp)
        (c := .push false) (d := .keep) rfl
      exact ⟨1+(1+(tmp.length+1)),by simp; omega,step0.trans (step1.trans (writeOnes false i o (false::ds) tmp))⟩

#print axioms subtractOne_value
#print axioms subtractSteps
end WidthPaper.ReadTwo.StackBinaryCounter
