import ScheduleCanonicalCase
import ReductionHeaderWords

set_option autoImplicit false
namespace WidthPaper.Corollaries
open WidthPaper.ReadTwo FinalHard.Blocks ReductionComplete ReductionComplete.StackWire
open private WidthPaper.ReductionComplete.FrameLoad.checked_natWord from ReductionHeaderWords

def graphAndBags (x : PathInstance) : Word :=
  listWord (fun p : Literal x.n × Literal x.n => literalWord p.1 ++ literalWord p.2) x.clauses
  ++ listWord (listWord fun i : Fin x.n => natWord i.val) x.bags
/-- Canonical optimization input contains the variable count, clauses and
actual bag stream, with no budget or other auxiliary information. -/
def objectiveWord (x : PathInstance) : Word := natWord x.n ++ graphAndBags x

theorem original_headers (x : PathInstance) :
    x.word = natWord x.n ++ (natWord x.budget ++ graphAndBags x) := by
  simp [PathInstance.word,graphAndBags,List.append_assoc]

theorem objective_length_le (x : PathInstance) : (objectiveWord x).length ≤ x.word.length := by
  rw [original_headers]
  simp [objectiveWord]

private def publishObjective : Block 5 :=
  (copyForward 0 1 6).seq ((copyForward 5 1 6).seq
  ((changeOne 1 (.push false)).seq (countInto 5 [1])))

def dropBudget : Program := .primitive (FrameLoad.loadHeaders.seq publishObjective).machine

theorem drop_budget_actual (x : PathInstance) :
    ∃ v ≤ 19*x.word.length+20, dropBudget.Runs x.word v (objectiveWord x) := by
  let base : Store 5 := fun _ => []
  let n := StackHeader.payload x.n
  let body := graphAndBags x
  have parsed : FrameLoad.readHeaders x.word =
      some (n,StackHeader.payload x.budget,body) := by
    rw [original_headers]; simp [FrameLoad.readHeaders,WidthPaper.ReductionComplete.FrameLoad.checked_natWord,n,body]
  obtain ⟨u,hu,A⟩ := FrameLoad.loadHeaders_ok base parsed
  let s := FrameLoad.registers (put base 5 (n ++ base 5)) body
    (StackHeader.payload x.budget).reverse [] [true]
  change FrameLoad.loadHeaders.Run (FrameLoad.registers base x.word [] [] []) u s at A
  have start : ((FrameLoad.loadHeaders.seq publishObjective).machine.initial x.word).stack =
    FrameLoad.registers base x.word [] [] [] := by funext i; fin_cases i <;> rfl
  rw [← start] at A
  have s0 : s 0 = body := rfl
  have s1 : s 1 = [] := rfl
  have s5 : s 5 = n := by change n++[]=n; exact List.append_nil _
  have s6 : s 6 = [] := rfl
  have B := copyForward_runs (0 : Bank 5) 1 6 (by decide) (by decide) (by decide) s s6
  rw [s0,s1,List.append_nil] at B
  let p := put s 1 body
  have p5 : p 5 = n := (put_other _ (by decide : (5 : Bank 5) ≠ 1) _).trans s5
  have p1 : p 1 = body := put_here ..
  have p6 : p 6 = [] := (put_other _ (by decide : (6 : Bank 5) ≠ 1) _).trans s6
  have C := copyForward_runs (5 : Bank 5) 1 6 (by decide) (by decide) (by decide) p p6
  rw [p5,p1] at C
  let q := put p 1 (n++body)
  have D := changeOne_run (1 : Bank 5) (.push false) q
  have q1 : q 1 = n++body := put_here ..
  rw [q1] at D
  let z := put q 1 (false :: (n++body))
  have z5 : z 5=n := by change z 5 = _; simp [z,q,put,p5]
  have E := countInto_run (5 : Bank 5) [1] z
  rw [z5] at E
  have output : counted (5 : Bank 5) [1] z 1 = objectiveWord x := by
    rw [counted_target _ _ _ _ (by decide) (by simp),z5]
    change marks n.length ++ false :: (n++body) = natWord x.n ++ body
    simp [natWord,marks,n,StackHeader.payload,List.append_assoc]
  have boundN : n.length ≤ x.word.length := by
    rw [original_headers]; simp [natWord,n,StackHeader.payload]
  have boundBody : body.length ≤ x.word.length := by rw [original_headers]; simp [body]; omega
  have H := Block.seq_run A (Block.seq_run B (Block.seq_run C (Block.seq_run D E)))
  exact ⟨_,by omega,.primitive (output ▸ H.physical)⟩

#print axioms objective_length_le
#print axioms drop_budget_actual
end WidthPaper.Corollaries
