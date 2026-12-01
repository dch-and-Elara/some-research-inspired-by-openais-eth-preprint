import ScheduleCrossLiteral
import ScheduleTriangles
import AddressRankReader

set_option autoImplicit false

namespace WidthPaper.ReductionComplete.Normalize

open ReadTwo FinalHard.Blocks StackWire

open private WidthPaper.ReductionComplete.Normalize.readArity from DenseNormalizeClause
open private WidthPaper.ReductionComplete.Normalize.incBy WidthPaper.ReductionComplete.Normalize.incBy_runs from ScheduleTriangles

private def writeCrossArity (k : Nat) : Block 12 :=
  (changeOne 2 .pop).seq ((changeOne 13 .pop).seq (emitCrossLiterals k))

private def writeCrossSmall : Block 12 := Block.test low (writeCrossArity 1) (writeCrossArity 0)
private def writeCrossLarge : Block 12 := Block.test low (writeCrossArity 3) (writeCrossArity 2)
private def chooseCrossArity : Block 12 := Block.test high writeCrossLarge writeCrossSmall

def emitCrossRow : Block 12 :=
  (WidthPaper.ReductionComplete.Normalize.readArity).seq
    (chooseCrossArity.seq (WidthPaper.ReductionComplete.Normalize.incBy 4 3))

theorem emitCrossRow_runs (ls : List (Nat × Bool)) (tail out : Word) (anchor M : Nat)
    (short : ls.length ≤ 3) (bounded : ∀ p ∈ ls, p.1 ≤ M) (atAnchor : anchor ≤ M) :
    ∃ t ≤ 366*M+248,
      emitCrossRow.Run (crossStore (numericRowWire ls++tail) out anchor) t
        (crossStore tail ((numericCNFWire (ls.map (numericCross anchor))).reverse++out) (anchor+3)) := by
  let wire := ls.flatMap numericLiteralWire++tail
  let new := (numericCNFWire (ls.map (numericCross anchor))).reverse++out
  let s := crossStore (numericRowWire ls++tail) out anchor
  let a := afterHeader s ls.length wire
  have A := readArity_runs s ls.length wire (by
    change numericRowWire ls++tail = DenseInput.arityBits ls.length++wire
    simp only [numericRowWire,wire,List.append_assoc])
  have C := changeOne_run (2 : Bank 12) .pop a
  let b := put a 2 []
  have C' : (changeOne 2 .pop).Run a 2 b := C
  have D := changeOne_run (13 : Bank 12) .pop b
  have d : put b 13 (StackOp.apply .pop (b 13)) = crossStore wire out anchor := by
    funext j
    fin_cases j <;> rfl
  rw [d] at D
  obtain ⟨u,hu,E⟩ := emitCrossLiterals_runs ls tail out anchor M bounded atAnchor
  have F : (writeCrossArity ls.length).Run a (2+(2+u)) (crossStore tail new anchor) := Block.seq_run C' (Block.seq_run D E)
  have arities : ls.length = 0 ∨ ls.length = 1 ∨ ls.length = 2 ∨ ls.length = 3 := by omega
  have H : chooseCrossArity.Run a (2+(2+u)+1+1) (crossStore tail new anchor) := by
    have lo : low (tops a) = (ls.length%2 == 1) := by simp [a,afterHeader,low,tops,put]
    have hi : high (tops a) = (ls.length/2 == 1) := by simp [a,afterHeader,high,tops]
    rcases arities with h | h | h | h
    all_goals rw [h] at F lo hi
    · exact Block.test_no (cond := high) (yes := writeCrossLarge) hi
        (Block.test_no (cond := low) (yes := writeCrossArity 1) lo F)
    · exact Block.test_no (cond := high) (yes := writeCrossLarge) hi
        (Block.test_yes (cond := low) (no := writeCrossArity 0) lo F)
    · exact Block.test_yes (cond := high) (no := writeCrossSmall) hi
        (Block.test_no (cond := low) (yes := writeCrossArity 3) lo F)
    · exact Block.test_yes (cond := high) (no := writeCrossSmall) hi
        (Block.test_yes (cond := low) (no := writeCrossArity 2) lo F)
  have r := WidthPaper.ReductionComplete.Normalize.incBy_runs 4 3 anchor (crossStore tail new anchor) rfl
  have e : put (crossStore tail new anchor) 4 (marks (anchor+3)) = crossStore tail new (anchor+3) := by
    funext j
    fin_cases j <;> rfl
  rw [e] at r
  have ub := Nat.mul_le_mul_left (122*M+76) short
  have ub' : (122*M+76)*3 = 366*M+228 := by omega
  rw [ub'] at ub
  exact ⟨_,by omega,Block.seq_run A (Block.seq_run H r)⟩

def numericCrossRows : Emitter.RawCNF → Nat → Emitter.RawCNF
  | [], _ => []
  | ls::rows, anchor => ls.map (numericCross anchor) ++ numericCrossRows rows (anchor+3)

/-- Iterate over physical row headers and literals, advancing the
clause-side triangle by three even on an empty row. -/
def emitCrossRows : Block 12 := Block.loop (nonempty 0) emitCrossRow

theorem emitCrossRows_runs (F : Emitter.RawCNF) (out : Word) (anchor M : Nat)
    (size : anchor+3*F.length ≤ M)
    (short : ∀ row ∈ F, row.length ≤ 3)
    (bounded : ∀ row ∈ F, ∀ p ∈ row, p.1 ≤ M) :
    ∃ t ≤ (366*M+249)*F.length+1,
      emitCrossRows.Run (crossStore (numericCNFWire F) out anchor) t
        (crossStore [] ((numericCNFWire (numericCrossRows F anchor)).reverse++out) (anchor+3*F.length)) := by
  induction F generalizing out anchor with
  | nil =>
    simpa only [List.length_nil,Nat.mul_zero,Nat.add_zero,Nat.zero_add,numericCNFWire,
      List.flatMap_nil,numericCrossRows,List.reverse_nil,List.nil_append] using
      (show ∃ t ≤ 1, emitCrossRows.Run (crossStore [] out anchor) t (crossStore [] out anchor)
          from ⟨1,le_rfl,Block.loop_done rfl⟩)
  | cons ls F ih =>
    have a : anchor ≤ M := by omega
    have b : anchor+3+3*F.length ≤ M := by simp only [List.length_cons] at size; omega
    obtain ⟨u,hu,A⟩ := emitCrossRow_runs ls (numericCNFWire F) out anchor M
      (short ls List.mem_cons_self) (bounded ls List.mem_cons_self) a
    obtain ⟨v,hv,B⟩ := ih ((numericCNFWire (ls.map (numericCross anchor))).reverse++out) (anchor+3) b
      (fun r hr => short r (List.mem_cons_of_mem _ hr)) (fun r hr => bounded r (List.mem_cons_of_mem _ hr))
    have nz : nonempty 0 (tops (crossStore (numericRowWire ls++numericCNFWire F) out anchor)) = true := rfl
    have all := Block.loop_step nz A B
    rw [show anchor+3+3*F.length = anchor+3*(ls::F).length by simp only [List.length_cons]; omega] at all
    refine ⟨u+v+1,?_,?_⟩
    · rw [List.length_cons,Nat.mul_succ]
      omega
    · simpa only [emitCrossRows,numericCNFWire,numericCrossRows,List.flatMap_append,List.flatMap_cons,
        List.reverse_append,List.append_assoc] using all

#print axioms emitCrossRow_runs
#print axioms emitCrossRows_runs

end WidthPaper.ReductionComplete.Normalize


