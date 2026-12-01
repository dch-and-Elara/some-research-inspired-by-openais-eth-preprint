import ReadTwoStackHeader

namespace WidthPaper.ReadTwo.StackBody

/-- Arity headers and literal signs retain their original representation.
Variable IDs are physically converted to the tagged fields used by the
record scanner. No counter scales with the magnitude of a variable ID. -/
def literal {n : Nat} (l : Literal n) : Word :=
  l.sign :: StackLookup.field (StackHeader.payload l.index.val)

def clause {n : Nat} (c : Clause n) : Word := listWord literal c

def original (x : Raw2CNF) : Word := x.clauses.flatMap (listWord literalWord)

def encoded (x : Raw2CNF) : Word := x.clauses.flatMap clause

private def vec {α : Type} (i o t r : α) : Fin 4 → α := ![i,o,t,r]

private def keep : StackOp := .keep
private def pop : StackOp := .pop
private def push : Bool → StackOp := .push

/-- The cursor reads the body left to right. Work stack 2 holds a unary
length, and work stack 3 accumulates the reversed output. -/
def machine : Machine where
  work := 2
  states := 17
  start := 0
  action q top :=
    let reject := some ((16 : Fin 17),vec keep (push false) keep keep)
    let take (b : Bool) (s : Fin 17) := some (s,vec pop keep keep (push b))
    match q.val, top 0 with
    | 0, none => some (14,vec keep keep keep keep)
    | 0, some true => take true 1
    | 1, some a => take a (if a then 3 else 2)
    | 2, some a => take a (if a then 6 else 0)
    | 3, some false => take false 4
    | 4, some true => take true 5
    | 5, some false => take false 7
    | 6, some a => take a 8
    | 7, some a => take a 9
    | 8, some true | 9, some true => some (q,vec pop keep (push true) keep)
    | 8, some false => some (10,vec pop keep keep keep)
    | 9, some false => some (11,vec pop keep keep keep)
    | 10, _ =>
      if (top 2).isNone then some (0,vec keep keep keep (push false))
      else some (12,vec keep keep pop (push true))
    | 11, _ =>
      if (top 2).isNone then some (6,vec keep keep keep (push false))
      else some (13,vec keep keep pop (push true))
    | 12, some a => take a 10
    | 13, some a => take a 11
    | 14, _ =>
      match top 3 with
      | none => some (16,vec keep (push true) keep keep)
      | some b => some (14,vec keep (push b) keep pop)
    | 16, _ => none
    | _, _ => reject

def frame (q : Fin 17) (i o t r : Word) : Frame machine := ⟨q,vec i o t r⟩

private theorem step {q s : Fin 17} {i o t r : Word} {a b c d : StackOp}
    (h : machine.action q (fun j => (vec i o t r j).head?) = some (s,vec a b c d)) :
    StackSteps machine (frame q i o t r) 1
      (frame s (a.apply i) (b.apply o) (c.apply t) (d.apply r)) := by
  apply StackSteps.cons h
  have eq : (fun j => (vec a b c d j).apply (vec i o t r j)) =
      vec (a.apply i) (b.apply o) (c.apply t) (d.apply r) := by
    funext j
    fin_cases j <;> rfl
  exact (congrArg (fun stk : Fin 4 → Word => (⟨s,stk⟩ : Frame machine)) eq).symm ▸
    StackSteps.nil _

private def lenState (more : Bool) : Fin 17 := if more then 9 else 8
private def tagState (more : Bool) : Fin 17 := if more then 11 else 10
private def dataState (more : Bool) : Fin 17 := if more then 13 else 12
private def signState (more : Bool) : Fin 17 := if more then 7 else 6
private def nextState (more : Bool) : Fin 17 := if more then 6 else 0

private theorem signs (more b : Bool) (tail rev : Word) :
    StackSteps machine (frame (signState more) (b::tail) [] [] rev) 1
      (frame (lenState more) tail [] [] (b::rev)) :=
  step (a := pop) (b := keep) (c := keep) (d := push b) (by cases more <;> rfl)

private theorem prefixOne (more : Bool) (tail ticks rev : Word) :
    StackSteps machine (frame (lenState more) (true::tail) [] ticks rev) 1
      (frame (lenState more) tail [] (true::ticks) rev) :=
  step (a := pop) (b := keep) (c := push true) (d := keep) (by cases more <;> rfl)

private theorem prefixEnd (more : Bool) (tail ticks rev : Word) :
    StackSteps machine (frame (lenState more) (false::tail) [] ticks rev) 1
      (frame (tagState more) tail [] ticks rev) :=
  step (a := pop) (b := keep) (c := keep) (d := keep) (by cases more <;> rfl)

private theorem tagging (more k : Bool) (i ticks rev : Word) :
    StackSteps machine (frame (tagState more) i [] (k::ticks) rev) 1
      (frame (dataState more) i [] ticks (true::rev)) := by
  exact step (a := keep) (b := keep) (c := pop) (d := push true)
    (by cases more <;> cases i <;> rfl)

private theorem digit (more b : Bool) (tail ticks rev : Word) :
    StackSteps machine (frame (dataState more) (b::tail) [] ticks rev) 1
      (frame (tagState more) tail [] ticks (b::rev)) :=
  step (a := pop) (b := keep) (c := keep) (d := push b) (by cases more <;> rfl)

private theorem tagEnd (more : Bool) (i rev : Word) :
    StackSteps machine (frame (tagState more) i [] [] rev) 1
      (frame (nextState more) i [] [] (false::rev)) := by
  exact step (a := keep) (b := keep) (c := keep) (d := push false)
    (by cases more <;> cases i <;> rfl)

private theorem data_loop (more : Bool) (ds tail ticks rev : Word)
    (h : ds.length = ticks.length) :
    StackSteps machine (frame (tagState more) (ds++tail) [] ticks rev) (2*ds.length+1)
      (frame (nextState more) tail [] [] ((StackLookup.field ds).reverse++rev)) := by
  induction ds generalizing ticks rev with
  | nil =>
    have ht : ticks = [] := List.length_eq_zero_iff.mp h.symm
    subst ticks
    exact tagEnd more tail rev
  | cons b bs ih =>
    cases ticks with
    | nil => simp at h
    | cons k ks =>
      have hl : bs.length = ks.length := by simpa using h
      have hr := (tagging more k (b::(bs++tail)) ks rev).trans
        ((digit more b (bs++tail) ks (true::rev)).trans (ih ks (b::true::rev) hl))
      have time : 1+(1+(2*bs.length+1)) = 2*(b::bs).length+1 := by simp; omega
      rw [time] at hr
      simpa [StackLookup.field,List.reverse_cons,List.append_assoc] using hr

private theorem prefix_loop (more : Bool) (k : Nat) (ds tail ticks rev : Word)
    (h : k + ticks.length = ds.length) :
    StackSteps machine
      (frame (lenState more) (List.replicate k true++false::(ds++tail)) [] ticks rev)
      (k+2*ds.length+2)
      (frame (nextState more) tail [] [] ((StackLookup.field ds).reverse++rev)) := by
  induction k generalizing ticks with
  | zero =>
    have hl : ds.length = ticks.length := by omega
    have hr := (prefixEnd more (ds++tail) ticks rev).trans (data_loop more ds tail ticks rev hl)
    have time : 1+(2*ds.length+1) = 0+2*ds.length+2 := by omega
    rw [time] at hr
    exact hr
  | succ k ih =>
    have hl : k+(true::ticks).length = ds.length := by simp; omega
    have hr := (prefixOne more (List.replicate k true++false::(ds++tail)) ticks rev).trans
      (ih (true::ticks) hl)
    have time : 1+(k+2*ds.length+2) = (k+1)+2*ds.length+2 := by omega
    rw [time] at hr
    simpa [List.replicate_succ] using hr

private theorem literal_steps {n : Nat} (l : Literal n) (more : Bool) (tail rev : Word) :
    StackSteps machine (frame (signState more) (literalWord l++tail) [] [] rev)
      (3*(StackHeader.payload l.index.val).length+3)
      (frame (nextState more) tail [] [] ((literal l).reverse++rev)) := by
  let ds := StackHeader.payload l.index.val
  let s := List.replicate ds.length true++false::(ds++tail)
  have h₁ := signs more l.sign s rev
  have h₂ := prefix_loop more ds.length ds tail [] (l.sign::rev) (by simp)
  have hr := h₁.trans h₂
  have t : 1+(ds.length+2*ds.length+2) = 3*ds.length+3 := by omega
  rw [t] at hr
  simpa [s,ds,literalWord,natWord,StackHeader.payload,literal,
    List.reverse_cons,List.append_assoc] using hr

private theorem arityZero (tail rev : Word) :
    StackSteps machine (frame 0 (natWord 0++tail) [] [] rev) 3
      (frame 0 tail [] [] ((natWord 0).reverse++rev)) := by
  exact (step (q := 0) (i := true::false::false::tail) (o := []) (t := []) (r := rev)
    (a := pop) (b := keep) (c := keep) (d := push true) rfl).trans
    ((step (q := 1) (i := false::false::tail) (o := []) (t := []) (r := true::rev)
      (a := pop) (b := keep) (c := keep) (d := push false) rfl).trans
    (step (q := 2) (i := false::tail) (o := []) (t := []) (r := false::true::rev)
      (a := pop) (b := keep) (c := keep) (d := push false) rfl))

private theorem arityOne (tail rev : Word) :
    StackSteps machine (frame 0 (natWord 1++tail) [] [] rev) 3
      (frame 6 tail [] [] ((natWord 1).reverse++rev)) := by
  exact (step (q := 0) (i := true::false::true::tail) (o := []) (t := []) (r := rev)
    (a := pop) (b := keep) (c := keep) (d := push true) rfl).trans
    ((step (q := 1) (i := false::true::tail) (o := []) (t := []) (r := true::rev)
      (a := pop) (b := keep) (c := keep) (d := push false) rfl).trans
    (step (q := 2) (i := true::tail) (o := []) (t := []) (r := false::true::rev)
      (a := pop) (b := keep) (c := keep) (d := push true) rfl))

private theorem arityTwo (tail rev : Word) :
    StackSteps machine (frame 0 (natWord 2++tail) [] [] rev) 5
      (frame 7 tail [] [] ((natWord 2).reverse++rev)) := by
  exact (step (q := 0) (i := true::true::false::true::false::tail) (o := []) (t := []) (r := rev)
    (a := pop) (b := keep) (c := keep) (d := push true) rfl).trans
    ((step (q := 1) (i := true::false::true::false::tail) (o := []) (t := []) (r := true::rev)
      (a := pop) (b := keep) (c := keep) (d := push true) rfl).trans
    ((step (q := 3) (i := false::true::false::tail) (o := []) (t := []) (r := true::true::rev)
      (a := pop) (b := keep) (c := keep) (d := push false) rfl).trans
    ((step (q := 4) (i := true::false::tail) (o := []) (t := []) (r := false::true::true::rev)
      (a := pop) (b := keep) (c := keep) (d := push true) rfl).trans
    (step (q := 5) (i := false::tail) (o := []) (t := []) (r := true::false::true::true::rev)
      (a := pop) (b := keep) (c := keep) (d := push false) rfl))))

private theorem originalLiteral_length {n : Nat} (l : Literal n) :
    (literalWord l).length = 2*(StackHeader.payload l.index.val).length+2 := by
  simp only [literalWord,natWord,StackHeader.payload,List.length_cons,List.length_append,
    List.length_replicate,List.length_nil]
  omega

private theorem clause_steps {n : Nat} (c : Clause n) (h : c.length ≤ 2) (tail rev : Word) :
    ∃ t ≤ 2*(listWord literalWord c).length,
      StackSteps machine (frame 0 (listWord literalWord c++tail) [] [] rev) t
        (frame 0 tail [] [] ((clause c).reverse++rev)) := by
  obtain _ | ⟨l,_ | ⟨r,_ | ⟨s,cs⟩⟩⟩ := c
  · refine ⟨3, ?_, ?_⟩
    · simp only [listWord,List.length_nil,List.flatMap_nil,List.append_nil]
      decide
    · simpa [listWord,clause] using arityZero tail rev
  · let hr := (arityOne (literalWord l++tail) rev).trans
      (literal_steps l false tail ((natWord 1).reverse++rev))
    refine ⟨3+(3*(StackHeader.payload l.index.val).length+3), ?_, ?_⟩
    · have hlen : (natWord 1).length = 3 := rfl
      simp only [listWord,List.length_cons,List.length_nil,List.flatMap_cons,List.flatMap_nil,
        List.append_nil,List.length_append,hlen,originalLiteral_length]
      omega
    · simpa [clause,listWord,List.reverse_append,List.append_assoc] using hr
  · let hr := (arityTwo (literalWord l++(literalWord r++tail)) rev).trans
      ((literal_steps l true (literalWord r++tail) ((natWord 2).reverse++rev)).trans
        (literal_steps r false tail ((literal l).reverse++((natWord 2).reverse++rev))))
    refine ⟨5+((3*(StackHeader.payload l.index.val).length+3)+
      (3*(StackHeader.payload r.index.val).length+3)), ?_, ?_⟩
    · have hlen : (natWord 2).length = 5 := rfl
      simp only [listWord,List.length_cons,List.length_nil,List.flatMap_cons,List.flatMap_nil,
        List.append_nil,List.length_append,hlen,originalLiteral_length]
      omega
    · simpa [clause,listWord,List.reverse_append,List.append_assoc] using hr
  · simp at h

private theorem body_steps {n : Nat} (cs : List (Clause n))
    (width : ∀ c ∈ cs, c.length ≤ 2) (rev : Word) :
    ∃ t ≤ 2*(cs.flatMap (listWord literalWord)).length,
      StackSteps machine (frame 0 (cs.flatMap (listWord literalWord)) [] [] rev) t
        (frame 0 [] [] [] ((cs.flatMap clause).reverse++rev)) := by
  induction cs generalizing rev with
  | nil => exact ⟨0, Nat.zero_le _, StackSteps.nil _⟩
  | cons c cs ih =>
    obtain ⟨s,hs,hc⟩ := clause_steps c (width c (by simp)) (cs.flatMap (listWord literalWord)) rev
    obtain ⟨t,ht,hr⟩ := ih (fun c hc => width c (List.mem_cons_of_mem _ hc)) ((clause c).reverse++rev)
    refine ⟨s+t, ?_, ?_⟩
    · simp only [List.flatMap_cons,List.length_append]
      omega
    · simpa only [List.flatMap_cons,List.reverse_append,List.append_assoc] using hc.trans hr

private theorem emit (rev out : Word) :
    machine.Runs (frame 14 [] out [] rev) (rev.length+2) (true::(rev.reverse++out)) := by
  induction rev generalizing out with
  | nil =>
    have h := step (q := 14) (i := []) (o := out) (t := []) (r := [])
      (a := keep) (b := push true) (c := keep) (d := keep) rfl
    exact h.run (.halt rfl)
  | cons b bs ih =>
    have h := step (q := 14) (i := []) (o := out) (t := []) (r := b::bs)
      (a := keep) (b := push b) (c := keep) (d := pop) rfl
    simpa [List.reverse_cons,List.append_assoc,Nat.add_left_comm,Nat.add_comm] using
      h.run (ih (b::out))

private theorem field_length (w : Word) : (StackLookup.field w).length = 2*w.length+1 := by
  induction w with
  | nil => rfl
  | cons b bs ih =>
    simp [StackLookup.field,ih]
    omega

private theorem literal_length {n : Nat} (l : Literal n) :
    (literal l).length = (literalWord l).length := by
  simp only [literal,literalWord,List.length_cons,field_length,natWord,StackHeader.payload,
    List.length_append,List.length_replicate,List.length_nil]
  omega

private theorem body_length {n : Nat} (cs : List (Clause n)) :
    (cs.flatMap clause).length = (cs.flatMap (listWord literalWord)).length := by
  have lits (ls : List (Literal n)) : (ls.flatMap literal).length = (ls.flatMap literalWord).length := by
    induction ls <;> simp_all [literal_length]
  induction cs <;> simp_all [clause,listWord]

def program : Program := .primitive machine

theorem program_runs (x : Raw2CNF) :
    ∃ t ≤ 3*(original x).length+3,
      program.Runs (original x) t (true::encoded x) := by
  obtain ⟨s,hs,h⟩ := body_steps x.clauses x.arity []
  have fin := step (q := 0) (i := []) (o := []) (t := []) (r := (encoded x).reverse)
    (a := keep) (b := keep) (c := keep) (d := keep) rfl
  have init : machine.initial (original x) = frame 0 (original x) [] [] [] := by
    apply congrArg (fun st : Fin 4 → Word => (⟨(0 : Fin 17),st⟩ : Frame machine))
    funext j
    fin_cases j <;> rfl
  refine ⟨s+(1+((encoded x).reverse.length+2)), ?_, .primitive ?_⟩
  · change s ≤ 2*(original x).length at hs
    have he : (encoded x).length = (original x).length := body_length x.clauses
    simp only [List.length_reverse,he]
    omega
  · rw [init]
    have hp := fin.run (emit (encoded x).reverse [])
    have hh : StackSteps machine (frame 0 (original x) [] [] []) s
        (frame 0 [] [] [] (encoded x).reverse) := by
      simpa only [List.append_nil] using h
    simpa only [List.reverse_reverse,List.append_nil] using hh.run hp

#print axioms program_runs

end WidthPaper.ReadTwo.StackBody

