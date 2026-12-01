import BodyMachine

namespace WidthPaper.ReadTwo.Complete.BodyMachine

set_option autoImplicit false
set_option maxHeartbeats 3000000

private def output (op : StackOp) : Bank StackOp := fun k => if k.val = 9 then op else .keep

def step {q q' : Label} {r s : Bank Word} {op : Bank StackOp}
    (action : machine.action q (fun j => (r j).head?) = some (q',op))
    (stacksEq : (fun j => (op j).apply (r j)) = s) :
    StackSteps machine (cfg q r) 1 (cfg q' s) := by
  apply StackSteps.cons action
  exact (congrArg (cfg q') stacksEq).symm ▸ .nil _

private def tagState (more : Bool) : Label := if more then emit 5 else emit 1
private def bitState (more : Bool) : Label := if more then emit 6 else emit 2
private def completed (more : Bool) : Label := if more then addr 3 0 else emit 3

private def copying (body limit budget cnt acc forward backward : Word) : Bank Word :=
  ![body,[],[],backward,forward,limit,budget,cnt,[],acc]

private theorem copyField (more : Bool) (body limit budget cnt digits backward acc : Word)
    (len : backward.length = digits.length) :
    StackSteps machine (cfg (tagState more) (copying body limit budget cnt acc digits backward))
      (2*digits.length+1)
      (cfg (completed more) (plain body limit budget cnt ((StackLookup.field digits).reverse++acc))) := by
  induction digits generalizing backward acc with
  | nil =>
    have hb : backward = [] := List.length_eq_zero_iff.mp len
    subst backward
    apply step (op := output (.push false))
    · cases more <;> rfl
    · funext i
      fin_cases i <;> rfl
  | cons b bs ih =>
    cases backward with
    | nil => simp at len
    | cons y ys =>
      have first : StackSteps machine
          (cfg (tagState more) (copying body limit budget cnt acc (b::bs) (y::ys))) 1
          (cfg (bitState more) (copying body limit budget cnt (true::acc) (b::bs) (y::ys))) := by
        apply step (op := output (.push true))
        · cases more <;> rfl
        · funext i
          fin_cases i <;> rfl
      let op : Bank StackOp := fun k => if k.val = 4 ∨ k.val = 3 then .pop else if k.val = 9 then .push b else .keep
      have digit : StackSteps machine
          (cfg (bitState more) (copying body limit budget cnt (true::acc) (b::bs) (y::ys))) 1
          (cfg (tagState more) (copying body limit budget cnt (b::true::acc) bs ys)) := by
        apply step (op := op)
        · cases more <;> rfl
        · funext i
          fin_cases i <;> rfl
      have run := first.trans (digit.trans (ih ys (b::true::acc) (by simpa using len)))
      have time : 1+(1+(2*bs.length+1)) = 2*(b::bs).length+1 := by simp; omega
      rw [time] at run
      simpa [StackLookup.field,List.reverse_cons,List.append_assoc] using run

def afterLiteral (more : Bool) : Label := if more then addr 4 14 else addr 3 14
def postLiteral (more : Bool) : Label := if more then addr 3 0 else addr 1 0

def litBank (tail n k c acc : Word) (l : NumLiteral) : Bank Word :=
  ![tail,[],[],l.2.reverse,l.2,n,k,c,[l.1],acc]

theorem emitLiteral (more : Bool) (tail n k c acc : Word) (l : NumLiteral) :
    ∃ t ≤ 2*l.2.length+4,
      StackSteps machine (cfg (afterLiteral more) (litBank tail n k c acc l)) t
        (cfg (postLiteral more) (plain tail n k c
          (if more then (signedField l).reverse++acc else false::((signedField l).reverse++acc)))) := by
  let start : Label := if more then emit 4 else emit 0
  have a : StackSteps machine (cfg (afterLiteral more) (litBank tail n k c acc l)) 1
      (cfg start (litBank tail n k c (true::acc) l)) := by
    apply step (op := output (.push true))
    · cases more <;> rfl
    · funext i
      fin_cases i <;> rfl
  let op : Bank StackOp := fun k => if k.val = 8 then .pop else if k.val = 9 then .push l.1 else .keep
  have b : StackSteps machine (cfg start (litBank tail n k c (true::acc) l)) 1
      (cfg (tagState more) (copying tail n k c (l.1::true::acc) l.2 l.2.reverse)) := by
    apply step (op := op)
    · dsimp [start]
      cases more <;> rfl
    · funext i
      fin_cases i <;> rfl
  have h := (a.trans b).trans (copyField more tail n k c l.2 l.2.reverse (l.1::true::acc) (by simp))
  cases more with
  | true =>
    refine ⟨1+1+(2*l.2.length+1),by omega,?_⟩
    simpa [signedField,List.reverse_cons,List.append_assoc] using h
  | false =>
    have finish (out : Word) : StackSteps machine (cfg (emit 3) (plain tail n k c out)) 1
        (cfg (addr 1 0) (plain tail n k c (false::out))) := by
      apply step (op := output (.push false)) rfl
      funext i
      fin_cases i <;> rfl
    refine ⟨1+1+(2*l.2.length+1)+1,by omega,?_⟩
    simpa [signedField,List.reverse_cons,List.append_assoc] using h.trans (finish _)

#print axioms emitLiteral
end WidthPaper.ReadTwo.Complete.BodyMachine
