import FieldCore
import ReadTwoStackSmoke

namespace WidthPaper.ReadTwo.Complete.Field

open StackLookup (regs ops)

set_option autoImplicit false
set_option maxHeartbeats 2800000

/-- Re-enter the field reader for each header field on the same input stack.
The three decoded fields are kept in separate banks. -/
def headerMachine : Machine where
  work := 6
  states := 26
  start := 0
  action q top :=
    if h : q.val < 24 then
      let j : Fin 3 := ⟨q.val/8,by omega⟩
      let here : Fin 8 := ⟨q.val%8,by omega⟩
      let go (s : Fin 8) : Fin 26 := ⟨j.val*8+s.val,by have := j.isLt; have := s.isLt; omega⟩
      if here.val = 6 then
        let out : Fin 26 := ⟨(j.val+1)*8,by have := j.isLt; omega⟩
        if let some b := top 1 then
          some (q, fun k => if k.val = 1 then .pop else if k.val = j.val+5 then .push b else .keep)
        else if (top 4).isSome then
          some (q, fun k => if k.val = 4 then .pop else .keep)
        else some (out,fun _ => .keep)
      else if here.val = 7 then some (25,fun _ => .keep)
      else
        (machine.action here (fun k => top ⟨k.val,k.isLt.trans (by decide)⟩)).map
          (fun (s,op) => (go s,fun k => if h : k.val < 5 then op ⟨k.val,h⟩ else .keep))
    else none

private def store {α : Type} (localReg : Fin 5 → α) (saved : Fin 3 → α) : Fin 8 → α :=
  ![localReg 0,localReg 1,localReg 2,localReg 3,localReg 4,saved 0,saved 1,saved 2]

private def state (j : Fin 3) (q : Fin 8) : Fin 26 :=
  ⟨8*j.val+q.val,by have := j.isLt; have := q.isLt; omega⟩

def headerFrame (j : Fin 3) (f : Frame machine) (saved : Fin 3 → Word) : Frame headerMachine :=
  ⟨state j f.state,store f.stack saved⟩

private theorem liftReadStep {f : Frame machine} {q : Fin 8} {op : Fin 5 → StackOp}
    (j : Fin 3) (saved : Fin 3 → Word)
    (h : machine.action f.state (fun k => (f.stack k).head?) = some (q,op)) :
    headerMachine.action (headerFrame j f saved).state (fun k => ((headerFrame j f saved).stack k).head?) =
      some (state j q,store op (fun _ => .keep)) := by
  have h₀ : f.state.val ≠ 6 := by
    intro e
    have hq : f.state = (6 : Fin 8) := Fin.ext e
    rw [hq] at h
    exact Option.noConfusion (show none = some (q,op) from h)
  have h₁ : f.state.val ≠ 7 := by
    intro e
    have hq : f.state = (7 : Fin 8) := Fin.ext e
    rw [hq] at h
    exact Option.noConfusion (show none = some (q,op) from h)
  have hj := j.isLt
  have hf : f.state.val < 8 := f.state.isLt
  have lt : 8*j.val+f.state.val < 24 := by omega
  have div : (8*j.val+f.state.val)/8 = j.val := by omega
  have mod : (8*j.val+f.state.val)%8 = f.state.val := by omega
  simp only [headerFrame,headerMachine,state,lt,dif_pos,mod,h₀,h₁,if_false,div]
  change (machine.action f.state (fun k => (f.stack k).head?)).map _ = _
  rw [h]
  apply congrArg some
  apply Prod.ext
  · apply Fin.ext
    exact congrArg (· + q.val) (Nat.mul_comm _ _)
  · funext k
    fin_cases k <;> rfl

theorem liftDecode {f g : Frame machine} {t : Nat} (j : Fin 3) (saved : Fin 3 → Word)
    (run : StackSteps machine f t g) :
    StackSteps headerMachine (headerFrame j f saved) t (headerFrame j g saved) := by
  induction run with
  | nil => exact .nil _
  | @cons f q op g t h _ ih =>
    apply StackSteps.cons (liftReadStep j saved h)
    have eq : (fun k => (store op (fun _ => .keep) k).apply (store f.stack saved k)) =
        store (fun k => (op k).apply (f.stack k)) saved := by
      funext k
      fin_cases k <;> rfl
    exact (congrArg (fun st : Fin 8 → Word => (⟨state j q,st⟩ : Frame headerMachine)) eq).symm ▸ ih

private def record (j : Fin 3) (value : Word) (bank : Fin 3 → Word) : Fin 3 → Word :=
  fun k => if k = j then value else bank k

private def closed (j : Fin 3) (body : Word) (bank : Fin 3 → Word) : Frame headerMachine :=
  ⟨⟨(j.val+1)*8,by change (j.val+1)*8 < 26; have := j.isLt; omega⟩,store (regs body [] [] [] []) bank⟩

private theorem pushField (j : Fin 3) (body digits copy : Word) (bank : Fin 3 → Word) :
    StackSteps headerMachine (headerFrame j (frame 6 body digits [] [] copy) bank)
      digits.length (headerFrame j (frame 6 body [] [] [] copy)
        (record j (digits.reverse ++ bank j) bank)) := by
  induction digits generalizing bank with
  | nil =>
    have h : record j (bank j) bank = bank := by
      funext k
      by_cases e : k = j
      · simp [record,e]
      · simp [record,e]
    simpa only [List.length_nil,List.reverse_nil,List.nil_append,h] using
      StackSteps.nil (headerFrame j (frame 6 body [] [] [] copy) bank)
  | cons b bs ih =>
    let op : Fin 8 → StackOp := fun k =>
      if k.val = 1 then .pop else if k.val = j.val+5 then .push b else .keep
    have h : headerMachine.action (state j 6)
        (fun k => (store (regs body (b::bs) [] [] copy) bank k).head?) =
        some (state j 6,op) := by
      fin_cases j <;> rfl
    have st : (fun k => (op k).apply (store (regs body (b::bs) [] [] copy) bank k)) =
        store (regs body bs [] [] copy) (record j (b::bank j) bank) := by
      funext k
      fin_cases j <;> fin_cases k <;> rfl
    have hs := ih (record j (b::bank j) bank)
    have eq : record j (bs.reverse ++ record j (b::bank j) bank j)
        (record j (b::bank j) bank) = record j ((b::bs).reverse ++ bank j) bank := by
      funext k
      by_cases e : k = j
      · simp [record,e,List.reverse_cons,List.append_assoc]
      · simp [record,e]
    rw [eq] at hs
    change StackSteps headerMachine (⟨state j 6,store (regs body bs [] [] copy)
      (record j (b::bank j) bank)⟩ : Frame headerMachine) _ _ at hs
    have run := StackSteps.cons
      (f := headerFrame j (frame 6 body (b::bs) [] [] copy) bank) h
      ((congrArg (fun v : Fin 8 → Word => (⟨state j 6,v⟩ : Frame headerMachine)) st).symm ▸ hs)
    simpa only [List.length_cons,Nat.add_comm] using run

private theorem clearDuplicate (j : Fin 3) (body copy : Word) (bank : Fin 3 → Word) :
    StackSteps headerMachine (headerFrame j (frame 6 body [] [] [] copy) bank)
      (copy.length+1) (closed j body bank) := by
  induction copy with
  | nil =>
    have h : headerMachine.action (state j 6) (fun k => (store (regs body [] [] [] []) bank k).head?) =
        some ((closed j body bank).state,fun _ => .keep) := by
      fin_cases j <;> rfl
    exact StackSteps.cons h (.nil _)
  | cons b bs ih =>
    let op : Fin 8 → StackOp := fun k => if k.val = 4 then .pop else .keep
    have h : headerMachine.action (state j 6)
        (fun k => (store (regs body [] [] [] (b::bs)) bank k).head?) =
        some (state j 6,op) := by
      fin_cases j <;> rfl
    have st : (fun k => (op k).apply (store (regs body [] [] [] (b::bs)) bank k)) =
        store (regs body [] [] [] bs) bank := by
      funext k
      fin_cases k <;> rfl
    change StackSteps headerMachine (⟨state j 6,store (regs body [] [] [] bs) bank⟩ : Frame headerMachine)
      _ _ at ih
    have run := StackSteps.cons
      (f := headerFrame j (frame 6 body [] [] [] (b::bs)) bank) h
      ((congrArg (fun v : Fin 8 → Word => (⟨state j 6,v⟩ : Frame headerMachine)) st).symm ▸ ih)
    simpa only [List.length_cons,Nat.add_left_comm,Nat.add_comm] using run

private theorem fieldPhase (j : Fin 3) (w : Word) (bank : Fin 3 → Word) :
    ∃ t ≤ 5*w.length+9, ∃ g,
      StackSteps headerMachine (headerFrame j (frame 0 w [] [] [] []) bank) t g ∧
      match readCanonical w with
      | none => g.state.val = 25
      | some (digits,body) => g = closed j body (record j (digits.reverse++bank j) bank) := by
  obtain ⟨t,ht,g,run,valid⟩ := decode_steps w
  have run' := liftDecode j bank run
  cases e : readCanonical w with
  | none =>
    have hg : g.state = (7 : Fin 8) := by simpa only [e,result] using valid
    have h : headerMachine.action (headerFrame j g bank).state
        (fun k => ((headerFrame j g bank).stack k).head?) =
          some ((25 : Fin 26),fun _ => .keep) := by
      change headerMachine.action (state j g.state) _ = _
      rw [hg]
      fin_cases j <;> rfl
    refine ⟨t+1,by omega,_,run'.trans (StackSteps.cons h (.nil _)),?_⟩
    rfl
  | some pair =>
    obtain ⟨digits,body⟩ := pair
    have hg : g = frame 6 body digits [] [] digits := by simpa only [e,result] using valid
    subst g
    have hd : digits.length ≤ w.length := by
      have he := congrArg List.length (readCanonical_exact e).2
      simp only [numberWord,List.length_append,List.length_replicate,List.length_cons,List.length_nil] at he
      omega
    let nextBank := record j (digits.reverse++bank j) bank
    refine ⟨t+(digits.length+(digits.length+1)),by omega,closed j body nextBank,?_ ,rfl⟩
    exact run'.trans ((pushField j body digits digits bank).trans (clearDuplicate j body digits nextBank))

def parseHeader (w : Word) : Option (Word × Word × Word × Word) := do
  let (n,s) ← readCanonical w
  let (budget,r) ← readCanonical s
  let (c,body) ← readCanonical r
  pure (n,budget,c,body)

private theorem suffix_short {w digits body : Word} (h : readCanonical w = some (digits,body)) :
    body.length ≤ w.length := by
  rw [(readCanonical_exact h).2,List.length_append]
  omega

theorem header_steps (w : Word) :
    ∃ t ≤ 15*w.length+27, ∃ g,
      StackSteps headerMachine (headerFrame 0 (frame 0 w [] [] [] []) (fun _ => [])) t g ∧
      match parseHeader w with
      | none => g.state.val = 25
      | some (n,budget,c,body) => g = closed 2 body ![n.reverse,budget.reverse,c.reverse] := by
  let bank : Fin 3 → Word := fun _ => []
  obtain ⟨a,ha,f,run,hf⟩ := fieldPhase 0 w bank
  cases e₀ : readCanonical w with
  | none => exact ⟨a,by omega,f,run,by simpa [parseHeader,e₀] using hf⟩
  | some first =>
    obtain ⟨n,s⟩ := first
    simp only [e₀] at hf
    subst f
    let bank₁ := record 0 (n.reverse++bank 0) bank
    have hs := suffix_short e₀
    obtain ⟨b,hb,f,run₁,hf⟩ := fieldPhase 1 s bank₁
    have run₁' : StackSteps headerMachine (closed 0 s bank₁) b f := run₁
    cases e₁ : readCanonical s with
    | none => exact ⟨a+b,by omega,f,run.trans run₁',by simpa [parseHeader,e₀,e₁] using hf⟩
    | some second =>
      obtain ⟨budget,r⟩ := second
      simp only [e₁] at hf
      subst f
      let bank₂ := record 1 (budget.reverse++bank₁ 1) bank₁
      have hr := suffix_short e₁
      obtain ⟨d,hd,g,run₂,hg⟩ := fieldPhase 2 r bank₂
      have run₂' : StackSteps headerMachine (closed 1 r bank₂) d g := run₂
      refine ⟨a+b+d,by omega,g,(run.trans run₁').trans run₂',?_⟩
      cases e₂ : readCanonical r with
      | none => simpa [parseHeader,e₀,e₁,e₂] using hg
      | some third =>
        obtain ⟨c,body⟩ := third
        have eq : record 2 (c.reverse++bank₂ 2) bank₂ = ![n.reverse,budget.reverse,c.reverse] := by
          funext k
          fin_cases k <;> simp [record,bank₂,bank₁,bank]
        simpa [parseHeader,e₀,e₁,e₂,eq] using hg

#print axioms liftDecode
#print axioms header_steps
end WidthPaper.ReadTwo.Complete.Field
