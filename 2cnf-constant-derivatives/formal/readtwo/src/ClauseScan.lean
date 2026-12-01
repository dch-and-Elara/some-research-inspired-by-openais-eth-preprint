import PendingRecords

namespace WidthPaper.ReadTwo.Complete.Scan

open StackLookup (field)

set_option autoImplicit false
set_option maxHeartbeats 4500000

/-- Clause records have two optional key fields. A present key has a
presence bit and its own tagged digits. An absent key is one false bit. -/
def slotWord : Option Word → Word
  | none => [false]
  | some key => true :: field key

def rowWord (row : Option Word × Option Word) : Word :=
  slotWord row.1 ++ slotWord row.2

def rowStream (rows : List (Option Word × Option Word)) : Word := rows.flatMap rowWord

def rowMatches (key : Word) (row : Option Word × Option Word) : Bool :=
  row.1 == some key || row.2 == some key

def setup (key : Word) (rows : List (Option Word × Option Word)) : Word :=
  field key ++ rowStream rows

/-- The result is a unary position terminated by false on success,
and the empty word on failure. The scan ignores absent slots and
restores the query after every compared key. -/
def machine : Machine where
  work := 3
  states := 18
  start := 0
  action q top :=
    let go (s : Fin 18) (i o k r p : StackOp) := some (s,![i,o,k,r,p])
    match q.val,top 0 with
    | 0,some true => go 1 .pop .keep .keep .keep .keep
    | 0,some false => go 2 .pop .keep .keep .keep .keep
    | 1,some b => go 0 .pop .keep .keep (.push b) .keep
    | 2,_ =>
      match top 3 with
      | some b => go 2 .keep .keep (.push b) .pop .keep
      | none => go 3 .keep .keep .keep .keep .keep
    | 3,some _ | 4,some _ =>
      if top 0 == some true then go (if q.val = 3 then 5 else 7) .pop .keep .keep .keep .keep
      else go (if q.val = 3 then 4 else 14) .pop .keep .keep .keep .keep
    | 5,some true => go 9 .pop .keep .keep .keep .keep
    | 6,some true => go 10 .pop .keep .keep .keep .keep
    | 7,some true => go 11 .pop .keep .keep .keep .keep
    | 8,some true => go 12 .pop .keep .keep .keep .keep
    | 5,some false | 6,some false | 7,some false | 8,some false =>
      let hit := (q.val == 5 || q.val == 7) && (top 2).isNone
      if hit then go 15 .pop (.push false) .keep .keep .keep
      else go (if q.val < 7 then 13 else 16) .pop .keep .keep .keep .keep
    | 9,some b | 10,some b | 11,some b | 12,some b =>
      let first := q.val < 11
      let good := q.val == 9 || q.val == 11
      match top 2 with
      | none => go (if first then 6 else 8) .pop .keep .keep .keep .keep
      | some c =>
        let good' := good && b == c
        go (if first then (if good' then 5 else 6) else (if good' then 7 else 8))
          .pop .keep .pop (.push c) .keep
    | 13,_ =>
      match top 3 with
      | none => go 4 .keep .keep .keep .keep .keep
      | some b => go 13 .keep .keep (.push b) .pop .keep
    | 14,_ => go 3 .keep .keep .keep .keep (.push true)
    | 15,_ =>
      match top 4 with
      | none => go 17 .keep .keep .keep .keep .keep
      | some _ => go 15 .keep (.push true) .keep .keep .pop
    | 16,_ =>
      match top 3 with
      | none => go 14 .keep .keep .keep .keep .keep
      | some b => go 16 .keep .keep (.push b) .pop .keep
    | _,_ => none

private def regs {α : Type} (i o k r p : α) : Fin 5 → α := ![i,o,k,r,p]
private def frame (q : Fin 18) (i o k r p : Word) : Frame machine := ⟨q,regs i o k r p⟩

private theorem step {q q' : Fin 18} {i o k r p : Word} {I O K R P : StackOp}
    (h : machine.action q (fun j => (regs i o k r p j).head?) = some (q',regs I O K R P)) :
    StackSteps machine (frame q i o k r p) 1
      (frame q' (I.apply i) (O.apply o) (K.apply k) (R.apply r) (P.apply p)) := by
  apply StackSteps.cons h
  have e : (fun j => (regs I O K R P j).apply (regs i o k r p j)) =
      regs (I.apply i) (O.apply o) (K.apply k) (R.apply r) (P.apply p) := by
    funext j
    fin_cases j <;> rfl
  exact (congrArg (fun st : Fin 5 → Word => (⟨q',st⟩ : Frame machine)) e).symm ▸ .nil _

private theorem rewindQuery (input key rev pos : Word) :
    StackSteps machine (frame 2 input [] key rev pos) (rev.length+1)
      (frame 3 input [] (rev.reverse++key) [] pos) := by
  induction rev generalizing key with
  | nil => exact step (I := .keep) (O := .keep) (K := .keep) (R := .keep) (P := .keep) rfl
  | cons b bs ih =>
    have h := step (q := 2) (q' := 2) (i := input) (o := []) (k := key) (r := b::bs) (p := pos)
      (I := .keep) (O := .keep) (K := .push b) (R := .pop) (P := .keep) rfl
    simpa [List.reverse_cons,List.append_assoc,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using h.trans (ih (b::key))

private theorem readQuery (key input rev : Word) :
    StackSteps machine (frame 0 (field key++input) [] [] rev []) (3*key.length+2+rev.length)
      (frame 3 input [] (rev.reverse++key) [] []) := by
  induction key generalizing rev with
  | nil =>
    have h := step (q := 0) (q' := 2) (i := false::input) (o := []) (k := []) (r := rev) (p := [])
      (I := .pop) (O := .keep) (K := .keep) (R := .keep) (P := .keep) rfl
    simpa [Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using h.trans (rewindQuery input [] rev [])
  | cons b bs ih =>
    have a := step (q := 0) (q' := 1) (i := true::b::(field bs++input)) (o := []) (k := []) (r := rev) (p := [])
      (I := .pop) (O := .keep) (K := .keep) (R := .keep) (P := .keep) rfl
    have c := step (q := 1) (q' := 0) (i := b::(field bs++input)) (o := []) (k := []) (r := rev) (p := [])
      (I := .pop) (O := .keep) (K := .keep) (R := .push b) (P := .keep) rfl
    have hr := a.trans (c.trans (ih (b::rev)))
    have time : 1+(1+(3*bs.length+2+(b::rev).length)) = 3*(b::bs).length+2+rev.length := by simp; omega
    rw [time] at hr
    simpa [field,List.reverse_cons,List.append_assoc] using hr

private def tag (first same : Bool) : Fin 18 :=
  if first then (if same then 5 else 6) else if same then 7 else 8

private def digit (first same : Bool) : Fin 18 :=
  if first then (if same then 9 else 10) else if same then 11 else 12

private def reset (first : Bool) : Fin 18 := if first then 13 else 16
private def nextSlot (first : Bool) : Fin 18 := if first then 4 else 14

private theorem restore (first : Bool) (input key rev pos : Word) :
    StackSteps machine (frame (reset first) input [] key rev pos) (rev.length+1)
      (frame (nextSlot first) input [] (rev.reverse++key) [] pos) := by
  induction rev generalizing key with
  | nil =>
    apply step (I := .keep) (O := .keep) (K := .keep) (R := .keep) (P := .keep)
    cases first <;> rfl
  | cons b bs ih =>
    have h : StackSteps machine (frame (reset first) input [] key (b::bs) pos) 1
        (frame (reset first) input [] (b::key) bs pos) := by
      apply step (I := .keep) (O := .keep) (K := .push b) (R := .pop) (P := .keep)
      cases first <;> rfl
    simpa [List.reverse_cons,List.append_assoc,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using h.trans (ih (b::key))

private def Matched (hit first : Bool) (input query rev pos : Word) (endFrame : Frame machine) : Prop :=
  if hit then ∃ k r, endFrame = frame 15 input [false] k r pos
  else endFrame = frame (nextSlot first) input [] (rev.reverse++query) [] pos
private theorem compareKey (first same : Bool) (cand query rev input pos : Word) :
    ∃ t ≤ 3*cand.length+rev.length+2, ∃ g,
      StackSteps machine (frame (tag first same) (field cand++input) [] query rev pos) t g ∧
        Matched (same && (cand == query)) first input query rev pos g := by
  induction cand generalizing same query rev with
  | nil =>
    by_cases h : (same && query.isEmpty) = true
    · have hs : StackSteps machine (frame (tag first same) (false::input) [] query rev pos) 1
          (frame 15 input [false] query rev pos) := by
        apply step (I := .pop) (O := .push false) (K := .keep) (R := .keep) (P := .keep)
        cases first <;> cases same <;> cases query <;> first | rfl | contradiction
      refine ⟨1,by simp,_,hs,?_⟩
      simp [Matched,h]
      exact ⟨query,rev,rfl⟩
    · have hs : StackSteps machine (frame (tag first same) (false::input) [] query rev pos) 1
          (frame (reset first) input [] query rev pos) := by
        apply step (I := .pop) (O := .keep) (K := .keep) (R := .keep) (P := .keep)
        cases first <;> cases same <;> cases query <;> first | rfl | contradiction
      refine ⟨1+(rev.length+1),by simp; omega,_,hs.trans (restore first input query rev pos),?_⟩
      simp [Matched,h]
  | cons b bs ih =>
    let tail := field bs++input
    have hs : StackSteps machine (frame (tag first same) (true::b::tail) [] query rev pos) 1
        (frame (digit first same) (b::tail) [] query rev pos) := by
      apply step (I := .pop) (O := .keep) (K := .keep) (R := .keep) (P := .keep)
      cases first <;> cases same <;> rfl
    cases query with
    | nil =>
      have pop : StackSteps machine (frame (digit first same) (b::tail) [] [] rev pos) 1
          (frame (tag first false) tail [] [] rev pos) := by
        apply step (I := .pop) (O := .keep) (K := .keep) (R := .keep) (P := .keep)
        cases first <;> cases same <;> rfl
      obtain ⟨t,ht,g,hr,hg⟩ := ih false [] rev
      refine ⟨1+(1+t),by simp only [List.length_cons]; omega,g,?_,?_⟩
      · simpa [tail,field] using hs.trans (pop.trans hr)
      · simpa using hg
    | cons q qs =>
      have pop : StackSteps machine (frame (digit first same) (b::tail) [] (q::qs) rev pos) 1
          (frame (tag first (same && b == q)) tail [] qs (q::rev) pos) := by
        apply step (I := .pop) (O := .keep) (K := .pop) (R := .push q) (P := .keep)
        cases first <;> cases same <;> rfl
      obtain ⟨t,ht,g,hr,hg⟩ := ih (same && b == q) qs (q::rev)
      have eq : (same && (b::bs == q::qs)) = ((same && b == q) && (bs == qs)) := by simp [Bool.and_assoc]
      rw [eq]
      refine ⟨1+(1+t),by simp only [List.length_cons] at *; omega,g,?_,?_⟩
      · simpa [tail,field] using hs.trans (pop.trans hr)
      · cases hit : ((same && b == q) && (bs == qs)) <;>
          simpa [Matched,hit,List.reverse_cons,List.append_assoc] using hg

private def slotState (first : Bool) : Fin 18 := if first then 3 else 4

private theorem readSlot (first : Bool) (slot : Option Word) (key input pos : Word) :
    ∃ t ≤ 3*(slotWord slot).length+2, ∃ g,
      StackSteps machine (frame (slotState first) (slotWord slot++input) [] key [] pos) t g ∧
        (if slot == some key then ∃ i k r, g = frame 15 i [false] k r pos
         else g = frame (nextSlot first) input [] key [] pos) := by
  cases slot with
  | none =>
    have ht : StackSteps machine (frame (slotState first) (false::input) [] key [] pos) 1
        (frame (nextSlot first) input [] key [] pos) := by
      apply step (I := .pop) (O := .keep) (K := .keep) (R := .keep) (P := .keep)
      cases first <;> rfl
    exact ⟨1,by decide,_,ht,rfl⟩
  | some v =>
    have ht : StackSteps machine (frame (slotState first) (true::(field v++input)) [] key [] pos) 1
        (frame (tag first true) (field v++input) [] key [] pos) := by
      apply step (I := .pop) (O := .keep) (K := .keep) (R := .keep) (P := .keep)
      cases first <;> rfl
    obtain ⟨t,ht',g,hr,hg⟩ := compareKey first true v key [] input pos
    have hf (w : Word) : (field w).length = 2*w.length+1 := by
      induction w with
      | nil => rfl
      | cons b bs ih => simp [field,ih]; omega
    refine ⟨1+t,by simp [slotWord,hf]; simp at ht'; omega,g,ht.trans hr,?_⟩
    simp only [Matched,Bool.true_and,List.reverse_nil,List.nil_append] at hg
    change if v == key then _ else _
    split
    · rename_i yes
      rw [if_pos yes] at hg
      obtain ⟨k,r,he⟩ := hg
      exact ⟨input,k,r,he⟩
    · rename_i no
      simpa only [if_neg no] using hg

private theorem writePos (i key rev p : Word) (h : p.all id = true) (out : Word) :
    machine.Runs (frame 15 i out key rev p) (p.length+2) (p++out) := by
  induction p generalizing out with
  | nil =>
    have ht := step (q := 15) (q' := 17) (i := i) (o := out) (k := key) (r := rev) (p := [])
      (I := .keep) (O := .keep) (K := .keep) (R := .keep) (P := .keep) rfl
    exact ht.run (Machine.Runs.halt (s := frame 17 i out key rev []) rfl)
  | cons b bs ih =>
    have hp : b = true ∧ bs.all id = true := by simpa using h
    obtain ⟨rfl,hp⟩ := hp
    have ht := step (q := 15) (q' := 15) (i := i) (o := out) (k := key) (r := rev) (p := true::bs)
      (I := .keep) (O := .push true) (K := .keep) (R := .keep) (P := .pop) rfl
    have eq : bs++true::out = true::bs++out := by
      have hb : bs = List.replicate bs.length true := by
        apply List.eq_replicate_of_mem
        intro v hv
        exact List.all_eq_true.mp hp v hv
      rw [hb]
      generalize bs.length = m
      induction m with
      | zero => rfl
      | succ m ih => simpa only [List.replicate_succ,List.cons_append] using congrArg (List.cons true) ih
    simpa [eq,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using ht.run (ih hp (true::out))

def position (p : Word) : Option Nat → Word
  | none => []
  | some j => List.replicate (p.length+j) true++[false]

private theorem scan (key : Word) (rows : List (Option Word × Option Word)) (n : Nat) :
    let pos : Word := List.replicate n true
    ∃ t ≤ 6*(rowStream rows).length+8*rows.length+n+3,
      machine.Runs (frame 3 (rowStream rows) [] key [] pos) t
        (position pos (rows.findIdx? (rowMatches key))) := by
  induction rows generalizing n with
  | nil =>
    refine ⟨1,by simp [rowStream],?_⟩
    exact .halt rfl
  | cons r rs ih =>
    obtain ⟨left,right⟩ := r
    let pos : Word := List.replicate n true
    let tail := rowStream rs
    have hp : pos.all id = true := by simp [pos]
    have lbl : pos.length = n := List.length_replicate
    have len : (rowStream ((left,right)::rs)).length =
        (slotWord left).length+(slotWord right).length+tail.length := by
      simp [rowStream,rowWord,tail,Nat.add_assoc]
    obtain ⟨a,ha,g,run,hg⟩ := readSlot true left key (slotWord right++tail) pos
    have ain : frame 3 (rowStream ((left,right)::rs)) [] key [] pos =
        frame (slotState true) (slotWord left++(slotWord right++tail)) [] key [] pos := by
      simp [rowStream,rowWord,slotState,tail,List.append_assoc]
    rw [← ain] at run
    by_cases hleft : (left == some key) = true
    · rw [if_pos hleft] at hg
      obtain ⟨i,k,r,rfl⟩ := hg
      have out := run.run (writePos i k r pos hp [false])
      refine ⟨a+(n+2),by rw [len]; simp only [List.length_cons]; omega,?_⟩
      simpa [position,rowMatches,hleft,pos,List.findIdx?_cons] using out
    · rw [if_neg hleft] at hg
      subst g
      obtain ⟨b,hb,g₂,rs₂,hs₂⟩ := readSlot false right key tail pos
      by_cases hright : (right == some key) = true
      · rw [if_pos hright] at hs₂
        obtain ⟨i,k,r,rfl⟩ := hs₂
        have out := (run.trans rs₂).run (writePos i k r pos hp [false])
        refine ⟨a+b+(n+2),by rw [len]; simp only [List.length_cons]; omega,?_⟩
        simpa [position,rowMatches,hright,pos,List.findIdx?_cons] using out
      · rw [if_neg hright] at hs₂
        subst g₂
        have pay := step (q := 14) (q' := 3) (i := tail) (o := []) (k := key) (r := []) (p := pos)
          (I := .keep) (O := .keep) (K := .keep) (R := .keep) (P := .push true) rfl
        obtain ⟨c,hc,hr⟩ := ih (n+1)
        have newPos : true::pos = List.replicate (n+1) true := List.replicate_succ.symm
        have rtime := ((run.trans rs₂).trans pay).run (newPos.symm ▸ hr)
        refine ⟨a+b+1+c,by rw [len]; change c ≤ 6*tail.length+8*rs.length+(n+1)+3 at hc
                           simp only [List.length_cons]; omega,?_⟩
        cases next : rs.findIdx? (rowMatches key) with
        | none => simpa [rowMatches,position,Bool.eq_false_of_not_eq_true hleft,
            Bool.eq_false_of_not_eq_true hright,List.findIdx?_cons,next] using rtime
        | some j => simpa [rowMatches,position,Bool.eq_false_of_not_eq_true hleft,
            Bool.eq_false_of_not_eq_true hright,List.findIdx?_cons,next,
            pos,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using rtime

/-- Physical first-host search on a given validated pending-record stream.
The input word consists of the binary variable key and two optional
key fields per record. Its length includes the entire searched stream. -/
theorem program_runs (key : Word) (rows : List (Option Word × Option Word)) :
    ∃ t ≤ 3*key.length+6*(rowStream rows).length+8*rows.length+5,
      (Program.primitive machine).Runs (setup key rows) t
        (position [] (rows.findIdx? (rowMatches key))) := by
  have start : machine.initial (setup key rows) = frame 0 (setup key rows) [] [] [] [] := by
    apply congrArg (fun st : Fin 5 → Word => (⟨(0 : Fin 18),st⟩ : Frame machine))
    funext j
    fin_cases j <;> rfl
  have init := readQuery key (rowStream rows) []
  simp only [List.length_nil,Nat.add_zero,List.reverse_nil,List.nil_append] at init
  obtain ⟨t,ht,hr⟩ := scan key rows 0
  exact ⟨3*key.length+2+t,by omega,.primitive (start.symm ▸ init.run hr)⟩

#print axioms program_runs

end WidthPaper.ReadTwo.Complete.Scan
