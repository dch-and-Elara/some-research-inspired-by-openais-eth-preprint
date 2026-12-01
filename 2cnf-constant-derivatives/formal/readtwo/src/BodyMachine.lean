import LiteralRead
import RawPrefix

namespace WidthPaper.ReadTwo.Complete.BodyMachine

set_option autoImplicit false
set_option maxHeartbeats 3000000

abbrev Bank (α : Type) := Fin 10 → α
abbrev Label := Fin 448

def addr (phase : Fin 7) (pc : Fin 64) : Label :=
  ⟨64*phase.val+pc.val,by have := phase.isLt; have := pc.isLt; omega⟩

def child {m : Machine} (bound : m.states ≤ 64) (phase : Fin 7) (q : Fin m.states) : Label :=
  addr phase ⟨q.val,Nat.lt_of_lt_of_le q.isLt bound⟩

structure Layout (m : Machine) where
  port : Fin (m.work+2) → Fin 10
  writes : (Fin (m.work+2) → StackOp) → Bank StackOp

def invoke (m : Machine) (bound : m.states ≤ 64) (phase : Fin 7) (layout : Layout m)
    (pc : Nat) (top : Bank (Option Bool)) (onExit : Option (Label × Bank StackOp)) :
    Option (Label × Bank StackOp) :=
  if h : pc < m.states then
    match m.action ⟨pc,h⟩ (fun k => top (layout.port k)) with
    | some (q,op) => some (child bound phase q,layout.writes op)
    | none => onExit
  else none

def prefixLayout : Layout Field.headerMachine where
  port k := ⟨k.val,k.isLt.trans (by decide)⟩
  writes r := ![r 0,r 1,r 2,r 3,r 4,r 5,r 6,r 7,.keep,.keep]

def countLayout : Layout ClauseCount.machine where
  port := ![0,1,7,2,3]
  writes r := ![r 0,r 1,r 3,r 4,.keep,.keep,.keep,r 2,.keep,.keep]

def arityLayout : Layout ClauseArity.machine where
  port k := ⟨k.val,k.isLt.trans (by decide)⟩
  writes r := ![r 0,r 1,r 2,r 3,r 4,.keep,.keep,.keep,.keep,.keep]

def literalLayout : Layout LiteralRead.machine where
  port := ![0,1,2,3,4,5,8]
  writes r := ![r 0,r 1,r 2,r 3,r 4,r 5,.keep,.keep,r 6,.keep]

def keep : Bank StackOp := fun _ => .keep

def reject : Label := addr 6 0
def accept : Label := addr 6 1
def emit (q : Fin 64) : Label := addr 5 q

private def next (q : Label) : Option (Label × Bank StackOp) := some (q,keep)
private def pushRecord (b : Bool) : Bank StackOp := fun k => if k.val = 9 then .push b else .keep

/-- A record is a sequence of tagged signed fields, terminated by a zero.
The accumulator holds the processed stream in reverse order. -/
def signedField (l : NumLiteral) : Word := true::l.1::StackLookup.field l.2
def signedClause (c : NumClause) : Word := c.flatMap signedField ++ [false]
def signedStream (cs : List NumClause) : Word := cs.flatMap signedClause

def machine : Machine where
  work := 8
  states := 448
  start := addr 0 0
  action q top :=
    let phase := q.val/64
    let pc := q.val%64
    if phase = 0 then invoke Field.headerMachine (by decide) 0 prefixLayout pc top
      (next (if pc = 24 then addr 1 0 else reject))
    else if phase = 1 then invoke ClauseCount.machine (by decide) 1 countLayout pc top
      (next (if pc = 4 then (if (top 0).isNone then accept else reject)
             else if pc = 5 then addr 2 0 else reject))
    else if phase = 2 then invoke ClauseArity.machine (by decide) 2 arityLayout pc top
      (if pc = 13 then some (addr 1 0,pushRecord false)
       else next (if pc = 14 then addr 3 0 else if pc = 12 then addr 4 0 else reject))
    else if phase = 3 then invoke LiteralRead.machine (by decide) 3 literalLayout pc top
      (if pc = 14 then some (emit 0,pushRecord true) else next reject)
    else if phase = 4 then invoke LiteralRead.machine (by decide) 4 literalLayout pc top
      (if pc = 14 then some (emit 4,pushRecord true) else next reject)
    else if phase = 5 then
      if pc = 0 ∨ pc = 4 then
        match top 8 with
        | some sign => some (emit (if pc = 0 then 1 else 5),
            fun k => if k.val = 8 then .pop else if k.val = 9 then .push sign else .keep)
        | none => next reject
      else if pc = 1 ∨ pc = 5 then
        if (top 4).isSome then some (emit (if pc = 1 then 2 else 6),pushRecord true)
        else some ((if pc = 1 then emit 3 else addr 3 0),pushRecord false)
      else if pc = 2 ∨ pc = 6 then
        match top 4 with
        | some b => some (emit (if pc = 2 then 1 else 5),
            fun k => if k.val = 4 ∨ k.val = 3 then .pop else if k.val = 9 then .push b else .keep)
        | none => next reject
      else if pc = 3 then some (addr 1 0,pushRecord false) else none
    else none

def cfg (q : Label) (r : Bank Word) : Frame machine := ⟨q,r⟩

def plain (body n budget count acc : Word) : Bank Word :=
  ![body,[],[],[],[],n,budget,count,[],acc]

/-- The record word contains literal signs and both occurrences when an
identifier is repeated. Every tag and delimiter is charged one bit. -/
theorem signedStream_length {n : Nat} (cs : List (Clause n)) :
    (signedStream (cs.map (List.map recordOf))).length ≤
      2*(cs.flatMap (listWord literalWord)).length := by
  have digits (a : Word) : (StackLookup.field a).length = 2*a.length+1 := by
    induction a with
    | nil => rfl
    | cons b a ih => simp [StackLookup.field,ih]; omega
  have lits (c : Clause n) : ((c.map recordOf).flatMap signedField).length ≤
      2*(c.flatMap literalWord).length := by
    induction c with
    | nil => rfl
    | cons l c ih =>
      simp only [List.map_cons,List.flatMap_cons,List.length_append,signedField,recordOf,
        List.length_cons,digits,literalWord,natWord,StackRawKeys.key,StackHeader.payload,
        List.length_replicate,List.length_nil]
      omega
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    have hc := lits c
    simp only [signedStream,List.map_cons,List.flatMap_cons,List.length_append,signedClause,
      List.length_cons,List.length_nil,listWord,natWord,List.length_replicate] at ih ⊢
    omega

#print axioms signedStream_length
end WidthPaper.ReadTwo.Complete.BodyMachine
