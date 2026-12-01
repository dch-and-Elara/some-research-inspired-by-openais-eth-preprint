import ReadTwoStackNat
import ReadTwoStackLookup

namespace WidthPaper.ReadTwo.StackHeader

/-- Three-argument header, in its original self-delimiting binary format. -/
def fields (a b c : Word) : Fin 3 → Word := ![a,b,c]

private def regs (i o t : Word) (store : Fin 3 → Word) : Fin 6 → Word :=
  ![i,o,t,store 0,store 1,store 2]

private def ops (i o t : StackOp) (store : Fin 3 → StackOp) : Fin 6 → StackOp :=
  ![i,o,t,store 0,store 1,store 2]

private def phase (j : Fin 3) (data : Bool) : Fin 8 :=
  ⟨2*j.val+data.toNat, by
    have h : data.toNat ≤ 1 := by cases data <;> decide
    have hj := j.isLt
    omega⟩

private def nextField (j : Fin 3) : Fin 8 :=
  ⟨2*j.val+2,by have := j.isLt; omega⟩

private def save (j : Fin 3) (b : Bool) : Fin 3 → StackOp :=
  fun k => if k = j then .push b else .keep

/-- This decoder reads the entire raw header into separate digit stacks.
The third field is the declared clause count. The body stays on input. -/
def machine : Machine where
  work := 4
  states := 8
  start := 0
  action s top :=
    if h : s.val < 6 then
      let j : Fin 3 := ⟨s.val/2,by omega⟩
      let fail := some (7,ops .keep (.push false) .keep (fun _ => .keep))
      if s.val % 2 = 0 then
        match top 0 with
        | none => fail
        | some true => some (phase j false,ops .pop .keep (.push true) (fun _ => .keep))
        | some false => some (phase j true,ops .pop .keep .keep (fun _ => .keep))
      else
        match top 2 with
        | none => some (nextField j,ops .keep .keep .keep (fun _ => .keep))
        | some _ =>
          match top 0 with
          | none => fail
          | some b => some (phase j true,ops .pop .keep .pop (save j b))
    else none

def frame (state : Fin 8) (i o ticks : Word) (store : Fin 3 → Word) : Frame machine :=
  ⟨state,regs i o ticks store⟩

private theorem step {q q' : Fin 8} {i o t : Word} {ds : Fin 3 → Word}
    {a b c : StackOp} {sv : Fin 3 → StackOp}
    (h : machine.action q (fun k => (regs i o t ds k).head?) = some (q',ops a b c sv)) :
    StackSteps machine (frame q i o t ds) 1
      (frame q' (a.apply i) (b.apply o) (c.apply t) (fun j => (sv j).apply (ds j))) := by
  apply StackSteps.cons h
  have eq : (fun j => (ops a b c sv j).apply (regs i o t ds j)) =
      regs (a.apply i) (b.apply o) (c.apply t) (fun j => (sv j).apply (ds j)) := by
    funext i
    fin_cases i <;> rfl
  exact (congrArg (fun st : Fin 6 → Word => (⟨q',st⟩ : Frame machine)) eq).symm ▸
    StackSteps.nil _

private theorem save_digit (j : Fin 3) (b : Bool) (store : Fin 3 → Word) :
    (fun k => (save j b k).apply (store k)) = Function.update store j (b::store j) := by
  funext k
  by_cases h : k = j
  · subst k
    simp [save,StackOp.apply]
  · simp [save,h,StackOp.apply]

private theorem ready (j : Fin 3) (tail : Word) (store : Fin 3 → Word) :
    StackSteps machine (frame (phase j true) tail [] [] store) 1
      (frame (nextField j) tail [] [] store) := by
  exact step (a := .keep) (b := .keep) (c := .keep) (sv := fun _ => .keep)
    (by fin_cases j <;> rfl)

private theorem data_step (j : Fin 3) (b k : Bool) (tail ticks : Word) (store : Fin 3 → Word) :
    StackSteps machine (frame (phase j true) (b::tail) [] (k::ticks) store) 1
      (frame (phase j true) tail [] ticks (Function.update store j (b::store j))) := by
  rw [← save_digit]
  exact step (a := .pop) (b := .keep) (c := .pop) (sv := save j b)
    (by fin_cases j <;> rfl)

private theorem data_ok (j : Fin 3) (ds tail ticks : Word) (store : Fin 3 → Word)
    (hk : ticks.length = ds.length) :
    StackSteps machine (frame (phase j true) (ds++tail) [] ticks store) (ds.length+1)
      (frame (nextField j) tail [] [] (Function.update store j (ds.reverse ++ store j))) := by
  induction ds generalizing ticks store with
  | nil =>
    have hnil : ticks = [] := List.length_eq_zero_iff.mp hk
    subst ticks
    simpa using ready j tail store
  | cons b bs ih =>
    cases ticks with
    | nil => simp at hk
    | cons k ks =>
      let st := Function.update store j (b :: store j)
      have step₀ := data_step j b k (bs++tail) ks store
      have htail := ih ks st (by simpa using hk)
      have eq : Function.update st j (bs.reverse ++ st j) =
          Function.update store j ((b :: bs).reverse ++ store j) := by
        funext u
        by_cases e : u = j
        · subst u
          simp [st,List.reverse_cons,List.append_assoc]
        · simp [st,e]
      rw [eq] at htail
      have hr := step₀.trans htail
      simpa [Nat.add_left_comm,Nat.add_comm,Nat.add_assoc] using hr

private theorem prefix_stop (j : Fin 3) (tail ticks : Word) (store : Fin 3 → Word) :
    StackSteps machine (frame (phase j false) (false::tail) [] ticks store) 1
      (frame (phase j true) tail [] ticks store) := by
  exact step (a := .pop) (b := .keep) (c := .keep) (sv := fun _ => .keep)
    (by fin_cases j <;> rfl)

private theorem prefix_tick (j : Fin 3) (tail ticks : Word) (store : Fin 3 → Word) :
    StackSteps machine (frame (phase j false) (true::tail) [] ticks store) 1
      (frame (phase j false) tail [] (true::ticks) store) := by
  exact step (a := .pop) (b := .keep) (c := .push true) (sv := fun _ => .keep)
    (by fin_cases j <;> rfl)

private theorem prefix_ok (j : Fin 3) (ds tail ticks : Word) (store : Fin 3 → Word)
    (more : Nat) (h : more+ticks.length = ds.length) :
    StackSteps machine (frame (phase j false) (List.replicate more true ++ false::(ds++tail))
      [] ticks store) (more+ds.length+2)
      (frame (nextField j) tail [] [] (Function.update store j (ds.reverse ++ store j))) := by
  induction more generalizing ticks with
  | zero =>
    have hl : ticks.length = ds.length := by simpa using h
    have rr := (prefix_stop j (ds++tail) ticks store).trans (data_ok j ds tail ticks store hl)
    simpa [Nat.add_left_comm,Nat.add_comm,Nat.add_assoc] using rr
  | succ more ih =>
    have ht : more+(true::ticks).length = ds.length := by simp; omega
    have rr := (prefix_tick j (List.replicate more true ++ false::(ds++tail)) ticks store).trans
      (ih (true::ticks) ht)
    simpa [List.replicate_succ,Nat.add_left_comm,Nat.add_comm,Nat.add_assoc] using rr

theorem field_steps (j : Fin 3) (ds tail : Word) (store : Fin 3 → Word) :
    StackSteps machine (frame (phase j false) (pairWord ds tail) [] [] store) (2*ds.length+2)
      (frame (nextField j) tail [] [] (Function.update store j (ds.reverse ++ store j))) := by
  have h := prefix_ok j ds tail [] store ds.length (by simp)
  simpa [pairWord,List.append_assoc,two_mul] using h

def payload (n : Nat) : Word := (Nat.toDigits 2 n).map (· == '1')

private theorem nat_pair (n : Nat) (tail : Word) :
    natWord n ++ tail = pairWord (payload n) tail := by
  simp [natWord,pairWord,payload,List.append_assoc]

/-- On each original raw encoding, the physical header leaves exactly the
original body and saves the declared universe size, budget and clause count. -/
theorem raw_header_steps (x : Raw2CNF) :
    StackSteps machine (machine.initial x.word)
      ((2*(payload x.n).length+2)+(2*(payload x.budget).length+2)+
        (2*(payload x.clauses.length).length+2))
      (frame 6 (x.clauses.flatMap (listWord literalWord)) [] []
        (fields (payload x.n).reverse (payload x.budget).reverse (payload x.clauses.length).reverse)) := by
  let oldBody := x.clauses.flatMap (listWord literalWord)
  let n := payload x.n
  let k := payload x.budget
  let m := payload x.clauses.length
  let e := fields [] [] []
  let n₁ := Function.update e (0 : Fin 3) (n.reverse ++ e 0)
  let n₂ := Function.update n₁ (1 : Fin 3) (k.reverse ++ n₁ 1)
  have h₁ := field_steps 0 n (pairWord k (pairWord m oldBody)) e
  have h₂ := field_steps 1 k (pairWord m oldBody) n₁
  have h₃ := field_steps 2 m oldBody n₂
  change StackSteps machine (frame 2 (pairWord k (pairWord m oldBody)) [] [] n₁)
    (2*k.length+2) (frame 4 (pairWord m oldBody) [] [] n₂) at h₂
  change StackSteps machine (frame 4 (pairWord m oldBody) [] [] n₂)
    (2*m.length+2) (frame 6 oldBody [] []
      (Function.update n₂ (2 : Fin 3) (m.reverse ++ n₂ 2))) at h₃
  have fin := (h₁.trans h₂).trans h₃
  have target : Function.update n₂ (2 : Fin 3) (m.reverse ++ n₂ 2) =
      fields n.reverse k.reverse m.reverse := by
    funext i
    fin_cases i <;> simp [n₂,n₁,e,fields,Function.update]
  have hword : x.word = pairWord n (pairWord k (pairWord m oldBody)) := by
    simp only [Raw2CNF.word,listWord,List.append_assoc]
    unfold n k m oldBody
    rw [nat_pair x.clauses.length, nat_pair x.budget, nat_pair x.n]
  have init : machine.initial x.word = frame 0 (pairWord n (pairWord k (pairWord m oldBody))) [] [] e := by
    rw [← hword]
    apply congrArg (fun st : Fin 6 → Word => (⟨(0 : Fin 8),st⟩ : Frame machine))
    funext j
    fin_cases j <;> rfl
  rw [init,← target]
  exact fin

#print axioms field_steps
#print axioms raw_header_steps

end WidthPaper.ReadTwo.StackHeader

