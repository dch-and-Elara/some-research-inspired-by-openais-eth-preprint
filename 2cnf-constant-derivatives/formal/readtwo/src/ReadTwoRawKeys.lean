import ReadTwoCanonicalDigits
import ReadTwoStackRaw
import ReadTwoRawOccurrences

namespace WidthPaper.ReadTwo.StackRawKeys

set_option autoImplicit false
set_option maxHeartbeats 2000000

open StackLookup (regs ops field)
open StackOccurrences (keysWord)

/-- The first three fields and every arity are consumed as data. Output is
the actual literal IDs as tagged keys. The separate validator checks the
header values, which this extraction phase does not need to retain. -/
def machine : Machine where
  work := 3
  states := 29
  start := 0
  action q top :=
    let fail := some ((28 : Fin 29), ops .keep (.push false) .keep .keep .keep)
    let go (s : Fin 29) (a b c d e : StackOp) := some (s,ops a b c d e)
    if h : q.val < 6 then
      if q.val % 2 = 0 then
        match top 0 with
        | some true => go q .pop .keep (.push true) .keep .keep
        | some false => go ⟨q.val+1,by omega⟩ .pop .keep .keep .keep .keep
        | none => fail
      else if (top 2).isNone then go ⟨q.val+1,by omega⟩ .keep .keep .keep .keep .keep
      else if (top 0).isSome then go q .pop .keep .pop .keep .keep
      else fail
    else
      match q.val, top 0 with
      | 6, none => go 26 .keep .keep .keep .keep .keep
      | 6, some true => go 7 .pop .keep .keep .keep .keep
      | 7, some false => go 8 .pop .keep .keep .keep .keep
      | 7, some true => go 9 .pop .keep .keep .keep .keep
      | 8, some false => go 6 .pop .keep .keep .keep .keep
      | 8, some true => go 12 .pop .keep .keep .keep .keep
      | 9, some false => go 10 .pop .keep .keep .keep .keep
      | 10, some true => go 11 .pop .keep .keep .keep .keep
      | 11, some false => go 13 .pop .keep .keep .keep .keep
      | 12, some _ => go 14 .pop .keep .keep .keep .keep
      | 13, some _ => go 15 .pop .keep .keep .keep .keep
      | 14, some true | 15, some true => go q .pop .keep (.push true) .keep .keep
      | 14, some false => go 16 .pop .keep .keep .keep .keep
      | 15, some false => go 17 .pop .keep .keep .keep .keep
      | 16, _ | 17, _ =>
        if (top 2).isNone then go (if q.val = 16 then 6 else 12) .keep .keep .keep .keep (.push false)
        else go (if q.val = 16 then 18 else 19) .keep .keep .pop .keep (.push true)
      | 18, some b => go 16 .pop .keep .keep .keep (.push b)
      | 19, some b => go 17 .pop .keep .keep .keep (.push b)
      | 26, _ =>
        match top 4 with
        | none => go 28 .keep .keep .keep .keep .keep
        | some b => go 26 .keep (.push b) .keep .keep .pop
      | 28, _ => none
      | _, _ => fail

private def frame (q : Fin 29) (i o t r : Word) : Frame machine := ⟨q,regs i o t [] r⟩

private theorem step {q q' : Fin 29} {i o t r : Word} {a b c e : StackOp}
    (h : machine.action q (fun j => (regs i o t [] r j).head?) = some (q',ops a b c .keep e)) :
    StackSteps machine (frame q i o t r) 1 (frame q' (a.apply i) (b.apply o) (c.apply t) (e.apply r)) := by
  apply StackSteps.cons h
  have eq : (fun j => (ops a b c .keep e j).apply (regs i o t [] r j)) =
      regs (a.apply i) (b.apply o) (c.apply t) [] (e.apply r) := by
    funext j
    fin_cases j <;> rfl
  exact (congrArg (fun st : Fin 5 → Word => (⟨q',st⟩ : Frame machine)) eq).symm ▸ .nil _

private def header (j : Fin 3) (body : Bool) : Fin 29 :=
  ⟨2*j.val+body.toNat,by have := j.isLt; cases body <;> simp <;> omega⟩
private def afterHeader (j : Fin 3) : Fin 29 := ⟨2*j.val+2,by have := j.isLt; omega⟩

private theorem skipDigits (j : Fin 3) (ticks ds tail : Word) (h : ticks.length = ds.length) :
    StackSteps machine (frame (header j true) (ds++tail) [] ticks []) (ds.length+1)
      (frame (afterHeader j) tail [] [] []) := by
  induction ds generalizing ticks with
  | nil =>
    have e : ticks = [] := List.length_eq_zero_iff.mp h
    subst ticks
    apply step (a := .keep) (b := .keep) (c := .keep) (e := .keep)
    fin_cases j <;> rfl
  | cons b bs ih =>
    cases ticks with
    | nil => simp at h
    | cons t ts =>
      have run : StackSteps machine (frame (header j true) (b::(bs++tail)) [] (t::ts) []) 1
          (frame (header j true) (bs++tail) [] ts []) := by
        apply step (a := .pop) (b := .keep) (c := .pop) (e := .keep)
        fin_cases j <;> rfl
      simpa [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using run.trans (ih ts (by simpa using h))

private theorem skipPrefix (j : Fin 3) (k : Nat) (ticks ds tail : Word) (h : k+ticks.length = ds.length) :
    StackSteps machine (frame (header j false) (List.replicate k true++false::(ds++tail)) [] ticks [])
      (k+ds.length+2) (frame (afterHeader j) tail [] [] []) := by
  induction k generalizing ticks with
  | zero =>
    have turn : StackSteps machine (frame (header j false) (false::(ds++tail)) [] ticks []) 1
        (frame (header j true) (ds++tail) [] ticks []) := by
      apply step (a := .pop) (b := .keep) (c := .keep) (e := .keep)
      fin_cases j <;> rfl
    simpa [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using
      turn.trans (skipDigits j ticks ds tail (by omega))
  | succ k ih =>
    have take : StackSteps machine
        (frame (header j false) (true::(List.replicate k true++false::(ds++tail))) [] ticks []) 1
        (frame (header j false) (List.replicate k true++false::(ds++tail)) [] (true::ticks) []) := by
      apply step (a := .pop) (b := .keep) (c := .push true) (e := .keep)
      fin_cases j <;> rfl
    simpa [List.replicate_succ,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using
      take.trans (ih (true::ticks) (by simpa [Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using h))

private theorem skipField (j : Fin 3) (n : Nat) (tail : Word) :
    StackSteps machine (frame (header j false) (natWord n++tail) [] [] [])
      ((natWord n).length+1) (frame (afterHeader j) tail [] [] []) := by
  let ds := StackHeader.payload n
  have time : (natWord n).length+1 = ds.length+ds.length+2 := by
    simp [natWord,ds,StackHeader.payload]
    omega
  rw [time]
  simpa [natWord,ds,StackHeader.payload,List.append_assoc] using
    skipPrefix j ds.length [] ds tail (by simp)

private def signState (more : Bool) : Fin 29 := if more then 13 else 12
private def lenState (more : Bool) : Fin 29 := if more then 15 else 14
private def tagState (more : Bool) : Fin 29 := if more then 17 else 16
private def bitState (more : Bool) : Fin 29 := if more then 19 else 18
private def nextState (more : Bool) : Fin 29 := if more then 12 else 6

private theorem keyBits (more : Bool) (ds ticks tail rev : Word) (h : ticks.length = ds.length) :
    StackSteps machine (frame (tagState more) (ds++tail) [] ticks rev) (2*ds.length+1)
      (frame (nextState more) tail [] [] ((field ds).reverse++rev)) := by
  induction ds generalizing ticks rev with
  | nil =>
    have e : ticks = [] := List.length_eq_zero_iff.mp h
    subst ticks
    apply step (a := .keep) (b := .keep) (c := .keep) (e := .push false)
    cases more <;> rfl
  | cons b bs ih =>
    cases ticks with
    | nil => simp at h
    | cons t ts =>
      have tag : StackSteps machine (frame (tagState more) (b::(bs++tail)) [] (t::ts) rev) 1
          (frame (bitState more) (b::(bs++tail)) [] ts (true::rev)) := by
        apply step (a := .keep) (b := .keep) (c := .pop) (e := .push true)
        cases more <;> rfl
      have read : StackSteps machine (frame (bitState more) (b::(bs++tail)) [] ts (true::rev)) 1
          (frame (tagState more) (bs++tail) [] ts (b::true::rev)) := by
        apply step (a := .pop) (b := .keep) (c := .keep) (e := .push b)
        cases more <;> rfl
      have run := tag.trans (read.trans (ih ts (b::true::rev) (by simpa using h)))
      have time : 1+(1+(2*bs.length+1)) = 2*(b::bs).length+1 := by simp; omega
      rw [time] at run
      simpa [field,List.reverse_cons,List.append_assoc] using run

private theorem keyPrefix (more : Bool) (k : Nat) (ds ticks tail rev : Word) (h : k+ticks.length = ds.length) :
    StackSteps machine (frame (lenState more) (List.replicate k true++false::(ds++tail)) [] ticks rev)
      (k+2*ds.length+2) (frame (nextState more) tail [] [] ((field ds).reverse++rev)) := by
  induction k generalizing ticks with
  | zero =>
    have turn : StackSteps machine (frame (lenState more) (false::(ds++tail)) [] ticks rev) 1
        (frame (tagState more) (ds++tail) [] ticks rev) := by
      apply step (a := .pop) (b := .keep) (c := .keep) (e := .keep)
      cases more <;> rfl
    have run := turn.trans (keyBits more ds ticks tail rev (by omega))
    rw [show 1+(2*ds.length+1) = 0+2*ds.length+2 by omega] at run
    exact run
  | succ k ih =>
    have take : StackSteps machine
        (frame (lenState more) (true::(List.replicate k true++false::(ds++tail))) [] ticks rev) 1
        (frame (lenState more) (List.replicate k true++false::(ds++tail)) [] (true::ticks) rev) := by
      apply step (a := .pop) (b := .keep) (c := .push true) (e := .keep)
      cases more <;> rfl
    simpa [List.replicate_succ,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using
      take.trans (ih (true::ticks) (by simpa [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using h))

def key {n : Nat} (v : Fin n) : Word := StackHeader.payload v.val

private theorem keySteps {n : Nat} (l : Literal n) (more : Bool) (tail rev : Word) :
    StackSteps machine (frame (signState more) (literalWord l++tail) [] [] rev)
      (3*(key l.index).length+3) (frame (nextState more) tail [] [] ((field (key l.index)).reverse++rev)) := by
  let ds := key l.index
  let input := List.replicate ds.length true++false::(ds++tail)
  have start : StackSteps machine (frame (signState more) (l.sign::input) [] [] rev) 1
      (frame (lenState more) input [] [] rev) := by
    apply step (a := .pop) (b := .keep) (c := .keep) (e := .keep)
    cases more <;> rfl
  have rr := start.trans (keyPrefix more ds.length ds [] tail rev (by simp))
  have time : 1+(ds.length+2*ds.length+2) = 3*ds.length+3 := by omega
  rw [time] at rr
  simpa [literalWord,natWord,input,ds,key,StackHeader.payload,List.append_assoc] using rr

private theorem arity0 (tail rev : Word) :
    StackSteps machine (frame 6 (natWord 0++tail) [] [] rev) 3 (frame 6 tail [] [] rev) := by
  exact (step (q := 6) (i := true::false::false::tail) (o := []) (t := []) (r := rev)
    (a := .pop) (b := .keep) (c := .keep) (e := .keep) rfl).trans
    ((step (q := 7) (i := false::false::tail) (o := []) (t := []) (r := rev)
      (a := .pop) (b := .keep) (c := .keep) (e := .keep) rfl).trans
      (step (q := 8) (i := false::tail) (o := []) (t := []) (r := rev)
        (a := .pop) (b := .keep) (c := .keep) (e := .keep) rfl))

private theorem arity1 (tail rev : Word) :
    StackSteps machine (frame 6 (natWord 1++tail) [] [] rev) 3 (frame 12 tail [] [] rev) := by
  exact (step (q := 6) (i := true::false::true::tail) (o := []) (t := []) (r := rev)
    (a := .pop) (b := .keep) (c := .keep) (e := .keep) rfl).trans
    ((step (q := 7) (i := false::true::tail) (o := []) (t := []) (r := rev)
      (a := .pop) (b := .keep) (c := .keep) (e := .keep) rfl).trans
      (step (q := 8) (i := true::tail) (o := []) (t := []) (r := rev)
        (a := .pop) (b := .keep) (c := .keep) (e := .keep) rfl))

private theorem arity2 (tail rev : Word) :
    StackSteps machine (frame 6 (natWord 2++tail) [] [] rev) 5 (frame 13 tail [] [] rev) := by
  exact (step (q := 6) (i := true::true::false::true::false::tail) (o := []) (t := []) (r := rev)
    (a := .pop) (b := .keep) (c := .keep) (e := .keep) rfl).trans
    ((step (q := 7) (i := true::false::true::false::tail) (o := []) (t := []) (r := rev)
      (a := .pop) (b := .keep) (c := .keep) (e := .keep) rfl).trans
      ((step (q := 9) (i := false::true::false::tail) (o := []) (t := []) (r := rev)
        (a := .pop) (b := .keep) (c := .keep) (e := .keep) rfl).trans
        ((step (q := 10) (i := true::false::tail) (o := []) (t := []) (r := rev)
          (a := .pop) (b := .keep) (c := .keep) (e := .keep) rfl).trans
          (step (q := 11) (i := false::tail) (o := []) (t := []) (r := rev)
            (a := .pop) (b := .keep) (c := .keep) (e := .keep) rfl))))

private theorem literal_size {n : Nat} (l : Literal n) :
    (literalWord l).length = 2*(key l.index).length+2 := by
  simp [literalWord,natWord,key,StackHeader.payload]
  omega

private theorem field_size (w : Word) : (field w).length = 2*w.length+1 := by
  induction w with
  | nil => rfl
  | cons b bs ih => simp [field,ih]; omega

abbrev keys {n : Nat} (cs : List (Clause n)) : List Word := (incidences cs).map key

private theorem clause {n : Nat} (c : Clause n) (h : c.length ≤ 2) (tail rev : Word) :
    ∃ t ≤ 2*(listWord literalWord c).length, StackSteps machine
      (frame 6 (listWord literalWord c++tail) [] [] rev) t
      (frame 6 tail [] [] ((keysWord (keys [c])).reverse++rev)) := by
  obtain _ | ⟨l,_ | ⟨r,_ | ⟨s,cs⟩⟩⟩ := c
  · refine ⟨3,by simp only [listWord,List.length_nil,List.flatMap_nil,List.append_nil,show (natWord 0).length = 3 by rfl]; decide,?_⟩
    simpa [listWord,keys,incidences,keysWord] using arity0 tail rev
  · have run := (arity1 (literalWord l++tail) rev).trans (keySteps l false tail rev)
    refine ⟨3+(3*(key l.index).length+3),?_,?_⟩
    · simp [listWord,literal_size,show (natWord 1).length = 3 by rfl]; omega
    · simpa [listWord,keys,incidences,keysWord,List.append_assoc] using run
  · have run := (arity2 (literalWord l++(literalWord r++tail)) rev).trans
      ((keySteps l true (literalWord r++tail) rev).trans
        (keySteps r false tail ((field (key l.index)).reverse++rev)))
    refine ⟨5+((3*(key l.index).length+3)+(3*(key r.index).length+3)),?_,?_⟩
    · simp [listWord,literal_size,show (natWord 2).length = 5 by rfl]; omega
    · simpa [listWord,keys,incidences,keysWord,List.append_assoc,List.reverse_append] using run
  · simp at h

private theorem clauses {n : Nat} (cs : List (Clause n)) (h : ∀ c ∈ cs, c.length ≤ 2) (rev : Word) :
    let input := cs.flatMap (listWord literalWord)
    ∃ t ≤ 2*input.length, StackSteps machine (frame 6 input [] [] rev) t
      (frame 6 [] [] [] ((keysWord (keys cs)).reverse++rev)) := by
  induction cs generalizing rev with
  | nil => exact ⟨0,by simp,.nil _⟩
  | cons c cs ih =>
    obtain ⟨a,ha,hr⟩ := clause c (h c (by simp)) (cs.flatMap (listWord literalWord)) rev
    obtain ⟨b,hb,hs⟩ := ih (fun c hc => h c (by simp [hc])) ((keysWord (keys [c])).reverse++rev)
    refine ⟨a+b,?_,?_⟩
    · simp only [List.flatMap_cons,List.length_append]; omega
    · simpa [keys,incidences,keysWord,List.reverse_append,List.append_assoc] using hr.trans hs

private theorem output (rev out : Word) :
    machine.Runs (frame 26 [] out [] rev) (rev.length+2) (rev.reverse++out) := by
  induction rev generalizing out with
  | nil =>
    have h := step (q := 26) (q' := 28) (i := []) (o := out) (t := []) (r := [])
      (a := .keep) (b := .keep) (c := .keep) (e := .keep) rfl
    exact h.run (.halt rfl)
  | cons b bs ih =>
    have h := step (q := 26) (q' := 26) (i := []) (o := out) (t := []) (r := b::bs)
      (a := .keep) (b := .push b) (c := .keep) (e := .pop) rfl
    simpa [List.reverse_cons,List.append_assoc,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using h.run (ih (b::out))

private theorem keys_size {n : Nat} (cs : List (Clause n)) :
    (keysWord (keys cs)).length ≤ (cs.flatMap (listWord literalWord)).length := by
  have single (c : Clause n) : (keysWord (c.map (fun l => key l.index))).length ≤ (c.flatMap literalWord).length := by
    induction c with
    | nil => rfl
    | cons l ls ih =>
      simp only [keysWord,List.map_cons,List.flatMap_cons,List.length_append,field_size,literal_size] at *
      omega
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    have hc := single c
    simp only [keysWord,keys,incidences,List.flatMap_cons,List.map_append,List.flatMap_append,List.length_append] at ih ⊢
    simp only [listWord,List.length_append]
    rw [List.map_map]
    simp only [Function.comp_def]
    change (List.flatMap field (List.map (fun l : Literal n => key l.index) c)).length ≤ _ at hc
    omega

def program : Program := .primitive machine

theorem program_runs (x : Raw2CNF) :
    ∃ t ≤ 3*x.word.length+7, program.Runs x.word t (keysWord (keys x.clauses)) := by
  let body := x.clauses.flatMap (listWord literalWord)
  let result := keysWord (keys x.clauses)
  let a := (natWord x.n).length
  let b := (natWord x.budget).length
  let c := (natWord x.clauses.length).length
  have len : x.word.length = a+b+c+body.length := by
    simp [Raw2CNF.word,listWord,a,b,c,body,Nat.add_assoc]
  have start : machine.initial x.word = frame 0 x.word [] [] [] := by
    apply congrArg (fun st : Fin 5 → Word => (⟨(0 : Fin 29),st⟩ : Frame machine))
    funext j
    fin_cases j <;> rfl
  have head : StackSteps machine (frame 0 x.word [] [] []) ((a+1)+((b+1)+(c+1))) (frame 6 body [] [] []) := by
    simpa [Raw2CNF.word,listWord,a,b,c,body,List.append_assoc] using
      (skipField 0 x.n (natWord x.budget++(natWord x.clauses.length++body))).trans
        ((skipField 1 x.budget (natWord x.clauses.length++body)).trans (skipField 2 x.clauses.length body))
  obtain ⟨t,ht,run⟩ := clauses x.clauses x.arity []
  have hr : StackSteps machine (frame 6 body [] [] []) t (frame 6 [] [] [] result.reverse) := by
    simpa [body,result] using run
  have finish : StackSteps machine (frame 6 [] [] [] result.reverse) 1 (frame 26 [] [] [] result.reverse) :=
    step (a := .keep) (b := .keep) (c := .keep) (e := .keep) rfl
  have print := output result.reverse []
  simp only [List.length_reverse,List.reverse_reverse,List.append_nil] at print
  have size : result.length ≤ body.length := keys_size _
  change t ≤ 2*body.length at ht
  exact ⟨_, by omega, .primitive (start.symm ▸ (head.trans (hr.trans finish)).run print)⟩

theorem key_injective (n : Nat) : Function.Injective (@key n) := by
  intro a b h
  apply Fin.ext
  simpa [key,StackHeader.payload,toDigits_read] using congrArg (readDigits 0) h

private theorem count_key {n : Nat} (vs : List (Fin n)) (v : Fin n) :
    (vs.map key).count (key v) = vs.count v := by
  induction vs with
  | nil => rfl
  | cons u us ih =>
    have same : (key u == key v) = (u == v) := by
      by_cases h : u = v
      · subst u
        simp
      · have hk : key u ≠ key v := fun eq => h (key_injective n eq)
        have a : (key u == key v) = false := beq_eq_false_iff_ne.mpr hk
        have b : (u == v) = false := beq_eq_false_iff_ne.mpr h
        rw [a,b]
    simp only [List.map_cons,List.count_cons,same,ih]

theorem readTwo_iff (x : Raw2CNF) : x.ReadTwo ↔ ∀ q, (keys x.clauses).count q ≤ 2 := by
  constructor
  · intro h q
    by_cases he : q ∈ keys x.clauses
    · obtain ⟨v,_,rfl⟩ := List.mem_map.mp he
      exact (count_key (incidences x.clauses) v).trans_le (h v)
    · rw [List.count_eq_zero_of_not_mem he]; exact Nat.zero_le _
  · intro h v
    exact (count_key (incidences x.clauses) v).symm.trans_le (h (key v))
theorem encoded_readTwo_runs (x : Raw2CNF) :
    ∃ bit : Bool, (bit = true ↔ x.ReadTwo) ∧
      ∃ t ≤ 12*x.word.length^2+3*x.word.length+10,
        (Program.then program StackOccurrences.program).Runs x.word t [bit] := by
  obtain ⟨a,ha,hr⟩ := program_runs x
  obtain ⟨b,hb,t,ht,hs⟩ := StackOccurrences.program_runs (keys x.clauses)
  have hl := keys_size x.clauses
  have hw : (keysWord (keys x.clauses)).length ≤ x.word.length := by
    simp only [Raw2CNF.word,listWord,List.length_append]
    omega
  have hsq := Nat.pow_le_pow_left hw 2
  exact ⟨b,hb.trans (readTwo_iff x).symm,a+1+t,by omega,.then hr hs⟩

#print axioms program_runs
#print axioms encoded_readTwo_runs

end WidthPaper.ReadTwo.StackRawKeys
