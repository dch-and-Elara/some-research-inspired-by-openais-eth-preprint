import ScheduleCrossRows

set_option autoImplicit false

namespace WidthPaper.ReductionComplete.Normalize

open ReadTwo FinalHard.Blocks StackWire

private def downTriangle : Block 12 :=
  (changeOne 4 .pop).seq ((changeOne 4 .pop).seq
    ((changeOne 4 .pop).seq (changeOne 0 (.push true))))

private def countTriangles : Block 12 := Block.loop (nonempty 4) downTriangle

def triangleCountStore (remaining total : Nat) : Store 12 :=
  fun j => if j = 4 then marks (3*remaining) else if j = 0 then marks total else []

private theorem downTriangle_runs (k n : Nat) : downTriangle.Run
    (triangleCountStore (k+1) n) 8 (triangleCountStore k (n+1)) := by
  let s := triangleCountStore (k+1) n
  let a := put s 4 (marks (3*k+2))
  let b := put a 4 (marks (3*k+1))
  let c := put b 4 (marks (3*k))
  have f := changeOne_run (4 : Bank 12) .pop s
  simp only [show s 4 = marks (3*k+3) from congrArg marks (by omega),← marks_cons,StackOp.apply,
    List.tail_cons] at f
  have f' : (changeOne 4 .pop).Run s 2 a := f
  have g := changeOne_run (4 : Bank 12) .pop a
  simp only [show a 4 = marks (3*k+2) from put_here ..,← marks_cons,StackOp.apply,List.tail_cons] at g
  have g' : (changeOne 4 .pop).Run a 2 b := g
  have h := changeOne_run (4 : Bank 12) .pop b
  simp only [show b 4 = marks (3*k+1) from put_here ..,← marks_cons,StackOp.apply,List.tail_cons] at h
  have h' : (changeOne 4 .pop).Run b 2 c := h
  have l := changeOne_run (0 : Bank 12) (.push true) c
  have out : put c 0 (StackOp.apply (.push true) (c 0)) = triangleCountStore k (n+1) := by
    funext j
    fin_cases j <;> rfl
  rw [out] at l
  exact Block.seq_run f' (Block.seq_run g' (Block.seq_run h' l))

private theorem countTriangles_runs (k n : Nat) :
    countTriangles.Run (triangleCountStore k n) (9*k+1) (triangleCountStore 0 (n+k)) := by
  induction k generalizing n with
  | zero => exact Block.loop_done rfl
  | succ k ih =>
    have nz : nonempty 4 (tops (triangleCountStore (k+1) n)) = true := by
      change (marks (3*(k+1))).head?.isSome = true
      rw [show 3*(k+1) = 3*k+2+1 by omega,← marks_cons]
      rfl
    have a := Block.loop_step nz (downTriangle_runs k n) (ih (n+1))
    rwa [show 8+(9*k+1)+1 = 9*(k+1)+1 by omega,show n+1+k = n+(k+1) by omega] at a

private def initTriangles : Block 12 :=
  (countTriangles.seq ((changeOne 4 (.push true)).seq (changeOne 5 (.push true)))).seq
    (changeOne 5 (.push true))

theorem initTriangles_runs (k : Nat) :
    initTriangles.Run (triangleCountStore k 0) (9*k+7) (triangleStore k 0 []) := by
  have A := countTriangles_runs k 0
  rw [Nat.zero_add] at A
  let s := triangleCountStore 0 k
  let a := put s 4 [true]
  let b := put a 5 [true]
  have C : (changeOne 4 (.push true)).Run s 2 a := changeOne_run ..
  have D : (changeOne 5 (.push true)).Run a 2 b := changeOne_run ..
  have E : (changeOne 5 (.push true)).Run b 2 (triangleStore k 0 []) := by
    have e := changeOne_run (5 : Bank 12) (.push true) b
    have out : put b 5 (StackOp.apply (.push true) (b 5)) = triangleStore k 0 [] := by
      funext j
      fin_cases j <;> rfl
    rwa [out] at e
  have run := Block.seq_run (Block.seq_run A (Block.seq_run C D)) E
  rwa [show 9*k+1+(2+2)+2 = 9*k+7 by omega] at run

/-- Compute the triangle count from the final cross-edge anchor, then
enumerate all internal edges. The supplied input is the machine's anchor. -/
def trianglesFromAnchor : Block 12 := initTriangles.seq emitTriangles

theorem trianglesFromAnchor_runs (k : Nat) :
    ∃ t ≤ (216*k+259)*k+8,
      trianglesFromAnchor.Run (triangleCountStore k 0) t
        (triangleStore 0 k ((numericCNFWire (numericTriangles k 0)).reverse)) := by
  obtain ⟨v,hv,b⟩ := emitTriangles_runs k 0 k [] (by omega)
  have a := initTriangles_runs k
  simp only [Nat.zero_add,List.append_nil] at b
  have port : (216*k+259)*k = (216*k+250)*k+9*k := by rw [← Nat.add_mul]
  exact ⟨9*k+7+v,by omega,Block.seq_run a b⟩

#print axioms trianglesFromAnchor_runs

end WidthPaper.ReductionComplete.Normalize

