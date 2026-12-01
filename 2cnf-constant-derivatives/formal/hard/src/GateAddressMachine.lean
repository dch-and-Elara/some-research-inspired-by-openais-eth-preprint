import CompactGateReader
import RelativeGateAddress
import Paper7.WordMultiTapeEmitterTermControl

namespace WidthPaper.FinalHard.RawTableau.AddressMachine
open WidthPaper.FinalHard.Blocks WidthPaper.FinalHard.Blocks.Block
open Paper7.WordSimulation.MultiTape.CounterCode.Stmt.Emitter
open RawTableau.CounterStack
set_option autoImplicit false
variable {k K : Nat}

def embedded (P : Printer Unit k) (lay : Layout (k+P.scratch) K) : Block K :=
  Code lay (fun _ => [true]) (sourceCode P)

/-- A resident fixed arithmetic printer: arbitrary live input registers,
empty assigned scratch, preserved non-output banks and a physically written unary result. -/
theorem embedded_runs (P : Printer Unit k) (lay : Layout (k+P.scratch) K)
    (v : Fin k → Nat) (N : Nat) (cap : ∀i,v i≤N) (s : Store K)
    (reg : ∀ i, s (lay.reg i)=marks (rawValues P.scratch v i)) :
    ∃ t ≤ 5*P.fee.eval N, (embedded P lay).Run s t
      (put s lay.out (marks (P.text v).length++s lay.out)) := by
  obtain ⟨u,hu,run⟩ := costed P v N cap
  have matchIn : Matches lay (fun _ : Unit => [true]) (s lay.out)
      ⟨rawValues P.scratch v,[]⟩ s := ⟨reg,by simp⟩
  have one (_ : Unit) : ([true] : Word).length ≤ 1 := le_rfl
  obtain ⟨t,ht,z,ex,m,un⟩ := CounterStack.costed (lay:=lay) one run (s lay.out) s matchIn
  have rep (xs : List Unit) : xs.flatMap (fun _ => [true]) = marks xs.length := by
    induction xs with
    | nil => rfl
    | cons a xs ih => simp [List.flatMap_cons,ih,marks,List.replicate_succ] 
  have eq : z=put s lay.out (marks (P.text v).length++s lay.out) := by
    funext i
    by_cases ho : i=lay.out
    · subst i; have h:=m.out
      change z lay.out=((P.text v).flatMap (fun _=>[true])).reverse++s lay.out at h
      rw [rep,marks_rev] at h
      rw [put_here];exact h
    · rw [put_other _ ho]
      by_cases hr : ∃ j, i=lay.reg j
      · obtain ⟨j,rfl⟩ := hr; exact (m.reg j).trans (reg j).symm
      · exact un i ho (fun j e=>hr ⟨j,e⟩)
  exact ⟨t,ht.trans (Nat.mul_le_mul_left 5 hu),eq ▸ ex⟩

def unary (e : Term k) : Printer Unit k := withTerm e (copies (Fin.last k) ())

theorem unary_text (e : Term k) (v : Fin k → Nat) :
    (unary e).text v = List.replicate (e.eval v) () := by
  rw [unary,term_value];simp [copies,Paper7.WordSimulation.MultiTape.CounterCode.Stmt.Emitter.extend]

/-- Inputs are w, total gates m, chronological index j and raw predecessor
distance r. Both comparisons use physical truncated subtraction. -/
def predPrinter : Printer Unit 4 :=
  let w : Term 4 := .var 0
  let m : Term 4 := .var 1
  let j : Term 4 := .var 2
  let r : Term 4 := .var 3
  let one : Term 4 := .constant 1
  ifLE (r.plus one) j (unary ((w.plus (m.minus j)).plus r))
    (ifLE ((r.minus j).plus one) w (unary ((w.minus one).minus (r.minus j))) (unary (w.plus m)))

theorem pred_text (v : Fin 4 → Nat) :
    predPrinter.text v=List.replicate (GateFields.addr (v 0) (v 1) (v 2) (v 3)) () := by
  simp only [predPrinter,le_test,unary_text,Term.plus,Term.minus,Term.eval,Bin.eval,
    Nat.add_one_le_iff,GateFields.addr]
  split_ifs <;> rfl

/-- Outgoing absolute ID of the gate; shares the same input register layout. -/
def outPrinter : Printer Unit 4 :=
  unary ((Term.var 0).plus ((Term.var 1).minus ((Term.var 2).plus (.constant 1))))

theorem out_text (v : Fin 4 → Nat) : outPrinter.text v=
    List.replicate (GateFields.outAddr (v 0) (v 1) (v 2)) () := by
  rw [outPrinter,unary_text];rfl

theorem pred_runs (lay : Layout (4+predPrinter.scratch) K)
    (v : Fin 4 → Nat) (N : Nat) (cap : ∀i,v i≤N) (s : Store K)
    (reg : ∀ i, s (lay.reg i)=marks (rawValues predPrinter.scratch v i)) :
    ∃ t ≤ 5*predPrinter.fee.eval N, (embedded predPrinter lay).Run s t
      (put s lay.out (marks (GateFields.addr (v 0) (v 1) (v 2) (v 3))++s lay.out)) := by
  simpa only [pred_text,List.length_replicate] using embedded_runs predPrinter lay v N cap s reg

theorem out_runs (lay : Layout (4+outPrinter.scratch) K)
    (v : Fin 4 → Nat) (N : Nat) (cap : ∀i,v i≤N) (s : Store K)
    (reg : ∀ i, s (lay.reg i)=marks (rawValues outPrinter.scratch v i)) :
    ∃ t ≤ 5*outPrinter.fee.eval N, (embedded outPrinter lay).Run s t
      (put s lay.out (marks (GateFields.outAddr (v 0) (v 1) (v 2))++s lay.out)) := by
  simpa only [out_text,List.length_replicate] using embedded_runs outPrinter lay v N cap s reg

end WidthPaper.FinalHard.RawTableau.AddressMachine
#print axioms WidthPaper.FinalHard.RawTableau.AddressMachine.pred_runs
#print axioms WidthPaper.FinalHard.RawTableau.AddressMachine.out_runs
