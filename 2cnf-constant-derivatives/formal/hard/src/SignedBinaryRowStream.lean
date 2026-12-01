import SignedClauseWriter
import ScheduleAssembleLayout
import ScheduleSerializeReversedBlock
import SchedulePullBackward

set_option autoImplicit false

namespace WidthPaper.ReductionComplete.Normalize.SignedBinary
open FinalHard.Blocks StackWire ReadTwo Emitter FinalTail

/-- Private wire cursor, reverse scalar accumulator and unary row count. -/
def castStore (input out : Word) (count : Nat) : Store 2 :=
  fun j => if j = 0 then input else if j = 1 then out else if j = 2 then marks count else []

private theorem pop_runs (b : Bool) (w o : Word) (c : Nat) :
    (changeOne (0 : Bank 2) .pop).Run (castStore (b::w) o c) 2 (castStore w o c) := by
  have A := changeOne_run (0 : Bank 2) .pop (castStore (b::w) o c)
  convert A using 1
  funext j
  fin_cases j <;> rfl

private theorem push_runs (b : Bool) (w o : Word) (c : Nat) :
    (changeOne (1 : Bank 2) (.push b)).Run (castStore w o c) 2 (castStore w (b::o) c) := by
  have A := changeOne_run (1 : Bank 2) (.push b) (castStore w o c)
  convert A using 1
  funext j
  fin_cases j <;> rfl

private theorem count_runs (w o : Word) (c : Nat) :
    (changeOne (2 : Bank 2) (.push true)).Run (castStore w o c) 2 (castStore w o (c+1)) := by
  have A := changeOne_run (2 : Bank 2) (.push true) (castStore w o c)
  convert A using 1
  funext j
  fin_cases j <;> rfl

private def passBit (b : Bool) : Block 2 := (changeOne 0 .pop).seq (changeOne 1 (.push b))
private theorem pass_runs (b : Bool) (w o : Word) (c : Nat) :
    (passBit b).Run (castStore (b::w) o c) 4 (castStore w (b::o) c) :=
  Block.seq_run (pop_runs b w o c) (push_runs b w o c)

private def copyTrueRun : Block 2 :=
  Block.loop (fun top => top 0 == some true) (passBit true)

private theorem copyTrueRun_runs (n : Nat) (tail out : Word) (c : Nat) :
    copyTrueRun.Run (castStore (marks n ++ false::tail) out c) (5*n+1)
      (castStore (false::tail) (marks n++out) c) := by
  induction n generalizing out with
  | zero =>
    exact Block.loop_done (by rfl)
  | succ n ih =>
    have gate : (tops (castStore (marks (n+1) ++ false::tail) out c) 0 == some true) = true := rfl
    have first := pass_runs true (marks n ++ false::tail) out c
    have rest := ih (true::out)
    have both := Block.loop_step (cond := fun v : Tops 2 => v 0 == some true) gate first rest
    have words : marks n ++ true::out = marks (n+1) ++ out := by
      change marks n ++ (marks 1 ++ out) = _
      rw [← List.append_assoc,marks_concat]
    simpa only [copyTrueRun,words,show 5*(n+1)+1 = 4+(5*n+1)+1 by omega] using both

private def transLiteral : Block 2 :=
  (changeOne 1 (.push false)).seq
    ((Block.test (fun top => top 0 == some true) (passBit true) (passBit false)).seq
      ((changeOne 1 (.push true)).seq (copyTrueRun.seq (passBit false))))

def literalTokens (a : Nat × Bool) : Word :=
  scalarRecord (.inl a.2) ++ scalarRecord (.inr a.1)

private theorem transLiteral_runs (v : Nat) (b : Bool) (t o : Word) (c : Nat) :
    transLiteral.Run (castStore (numericLiteralWire (v,b) ++ t) o c) (10*v+14)
      (castStore t ((literalTokens (v,b)).reverse ++ o) c) := by
  let a := ordinalField v ++ t
  have A := push_runs false (b::a) o c
  have P := pass_runs b a (false::o) c
  have B : (Block.test (fun top : Tops 2 => top 0 == some true) (passBit true) (passBit false)).Run
      (castStore (b::a) (false::o) c) 5 (castStore a (b::false::o) c) := by
    cases b with
    | false => exact Block.test_no (by rfl) P
    | true => exact Block.test_yes (by rfl) P
  have C := push_runs true a (b::false::o) c
  have D := copyTrueRun_runs (2*v) t (true::b::false::o) c
  have E := pass_runs false t (marks (2*v) ++ true::b::false::o) c
  have af : a = marks (2*v) ++ false::t := by
    simp only [a,ordinalField_marks,List.append_assoc,List.singleton_append]
  rw [← af] at D
  have endfmt : (literalTokens (v,b)).reverse ++ o = false::(marks (2*v) ++ true::b::false::o) := by
    simp only [literalTokens,scalarRecord,List.reverse_cons,ordinalReverse,
      List.nil_append,List.cons_append,List.append_assoc]
  rw [endfmt,show 10*v+14 = 2+(5+(2+((5*(2*v)+1)+4))) by omega]
  exact Block.seq_run A (Block.seq_run B (Block.seq_run C (Block.seq_run D E)))

def rowTokens (e : RawEdge) : Word := literalTokens e.1 ++ literalTokens e.2
def inputRows (es : List RawEdge) : Word := numericCNFWire (es.map fun e => [e.1,e.2])
def outputRows (es : List RawEdge) : Word := es.flatMap rowTokens

private def transRow : Block 2 :=
  (changeOne 0 .pop).seq ((changeOne 0 .pop).seq
    (transLiteral.seq (transLiteral.seq (changeOne 2 (.push true)))))

private theorem transRow_runs (a b : Nat) (h k : Bool) (t o : Word) (c : Nat) :
    transRow.Run (castStore (numericRowWire [(a,h),(b,k)] ++ t) o c) (10*(a+b)+34)
      (castStore t ((rowTokens ((a,h),(b,k))).reverse ++ o) (c+1)) := by
  let y := numericLiteralWire (b,k) ++ t
  let x := numericLiteralWire (a,h) ++ y
  have A := pop_runs false (true::x) o c
  have B := pop_runs true x o c
  have C := transLiteral_runs a h y o c
  have D := transLiteral_runs b k t ((literalTokens (a,h)).reverse++o) c
  have E := count_runs t ((literalTokens (b,k)).reverse++((literalTokens (a,h)).reverse++o)) c
  have inp : numericRowWire [(a,h),(b,k)] ++ t = false::true::x := by
    simp only [numericRowWire,DenseInput.arityBits,List.length_cons,List.length_nil,
      List.flatMap_cons,List.flatMap_nil,List.append_nil,List.cons_append,List.nil_append,
      List.append_assoc,x,y]; rfl
  rw [inp,show 10*(a+b)+34 = 2+(2+(10*a+14+(10*b+14+2))) by omega]
  simpa only [transRow,rowTokens,List.reverse_append,List.append_assoc] using
    (Block.seq_run A (Block.seq_run B (Block.seq_run C (Block.seq_run D E))))

def transRows : Block 2 := Block.loop (nonempty 0) transRow

theorem transRows_runs (es : List RawEdge) (c : Nat) (o : Word) :
    ∃ t ≤ 8*(inputRows es).length+1, transRows.Run (castStore (inputRows es) o c) t
      (castStore [] ((outputRows es).reverse++o) (c+es.length)) := by
  induction es generalizing o c with
  | nil => exact ⟨1,by decide,Block.loop_done (by rfl)⟩
  | cons e es ih =>
    rcases e with ⟨⟨a,h⟩,b,k⟩
    let e : RawEdge := ((a,h),(b,k))
    let w := inputRows es
    let q := (rowTokens e).reverse++o
    have A := transRow_runs a b h k w o c
    obtain ⟨t,ht,B⟩ := ih (c+1) q
    have hd : inputRows (e::es) = numericRowWire [(a,h),(b,k)] ++ w := rfl
    have gate : nonempty (0 : Bank 2) (tops (castStore (inputRows (e::es)) o c)) = true := rfl
    have ra := Block.loop_step gate (hd.symm ▸ A) B
    have il : (numericRowWire [(a,h),(b,k)]).length = 2*a+2*b+6 := by
      simp only [numericRowWire,DenseInput.arityBits,List.length_cons,List.length_nil,
        List.flatMap_cons,List.flatMap_nil,List.append_nil,List.length_append,numericLiteralWire,
        ordinalField_marks,marks_len]; omega
    refine ⟨10*(a+b)+34+t+1,?_,?_⟩
    · rw [hd,List.length_append,il]; change t ≤ 8*w.length+1 at ht; omega
    · simpa only [e,transRows,outputRows,List.flatMap_cons,List.length_cons,List.reverse_append,
        List.append_assoc,show c+(es.length+1) = c+1+es.length by omega,q] using ra

#print axioms transRows_runs

end WidthPaper.ReductionComplete.Normalize.SignedBinary