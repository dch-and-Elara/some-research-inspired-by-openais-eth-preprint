import ScheduleSignedDegree
import ScheduleEdgeLexFields
import SchedulePullBackward

set_option autoImplicit false

namespace WidthPaper.ReductionComplete.Normalize

open FinalHard.Blocks StackWire ReadTwo

/-- Literal positive-edge record already produced by the live sorter. -/
def scalarEdge (e : EdgeIds) : Word :=
  [false,true,true] ++ ordinalField e.1 ++ [false,true,true] ++ ordinalField e.2

theorem edgeFields_eq_scalarEdges (es : List EdgeIds) :
    edgeFields es = es.flatMap scalarEdge := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    rcases e with ⟨u,v⟩
    have exactEdge : scalarStream (positiveClauseScalars (u,v)) = scalarEdge (u,v) := by
      simp [scalarStream,positiveClauseScalars,scalarRecord,scalarEdge,List.append_assoc]
    simp only [edgeFields,List.flatMap_cons,scalarStream,List.flatMap_append]
    change scalarStream (positiveClauseScalars (u,v)) ++ edgeFields es = _
    rw [exactEdge,ih]

def scalarEdgeStore (wire out : Word) : Store 12 :=
  fun j => if j = 0 then wire else if j = 8 then out else []

private def popTags : Block 12 :=
  (changeOne 0 .pop).seq ((changeOne 0 .pop).seq (changeOne 0 .pop))

private theorem popTags_runs (s : Store 12) (tail : Word)
    (read : s 0 = [false,true,true]++tail) :
    popTags.Run s 6 (put s 0 tail) := by
  let s₁ := put s 0 (true::true::tail)
  let s₂ := put s 0 (true::tail)
  have A := changeOne_run (0 : Bank 12) .pop s
  have B := changeOne_run (0 : Bank 12) .pop s₁
  have C := changeOne_run (0 : Bank 12) .pop s₂
  simp only [read,List.cons_append,List.nil_append,StackOp.apply,List.tail_cons] at A
  simp only [s₁,put_here,StackOp.apply,List.tail_cons,put_again] at B
  simp only [s₂,put_here,StackOp.apply,List.tail_cons,put_again] at C
  exact Block.seq_run A (Block.seq_run B C)

private def readScalarEndpoint (j : Bank 12) (j₀ : (0 : Bank 12) ≠ j) (j₂ : (2 : Bank 12) ≠ j) : Block 12 :=
  popTags.seq (readTagAt 0 2 j (by decide) j₀ j₂)

private theorem readScalarEndpoint_runs (j : Bank 12) (j₀ : (0 : Bank 12) ≠ j)
    (j₂ : (2 : Bank 12) ≠ j) (s : Store 12) (tail : Word) (n : Nat)
    (input : s 0 = [false,true,true] ++ ordinalField n ++ tail)
    (resultEmpty : s j = []) :
    (readScalarEndpoint j j₀ j₂).Run s (2*n+8) (put (put s 0 tail) j (marks n)) := by
  have A := popTags_runs s (ordinalField n ++ tail) (by simpa only [List.append_assoc] using input)
  let q := put s 0 (ordinalField n ++ tail)
  have ej : q j = [] := (put_other _ j₀.symm _).trans resultEmpty
  have B := readTagAt_runs (0 : Bank 12) 2 j (by decide) j₀ j₂ q (marks n) tail rfl
  rw [ej,marks_rev,marks_len,List.append_nil] at B
  change (readTagAt 0 2 j (by decide) j₀ j₂).Run q (2*n+2) (put (put (put s 0 (ordinalField n++tail)) 0 tail) j (marks n)) at B
  rw [put_again] at B
  simpa only [readScalarEndpoint,show 6+(2*n+2) = 2*n+8 by omega] using Block.seq_run A B

private def scalarEdgeStep : Block 12 :=
  (readScalarEndpoint 3 (by decide) (by decide)).seq
    ((readScalarEndpoint 4 (by decide) (by decide)).seq
      ((writeTruthRows [[(0,true),(1,true)]]).seq ((clear 3).seq (clear 4))))

private theorem scalarEdgeStep_runs (e : EdgeIds) (tail out : Word) (M : Nat)
    (fits : e.1 ≤ M ∧ e.2 ≤ M) :
    ∃ t ≤ 52*M+60,
      scalarEdgeStep.Run (scalarEdgeStore (scalarEdge e ++ tail) out) t
        (scalarEdgeStore tail ((numericRowWire (positiveRow e.1 e.2)).reverse ++ out)) := by
  rcases e with ⟨u,v⟩
  let next := [false,true,true]++ordinalField v++tail
  let s := scalarEdgeStore (scalarEdge (u,v)++tail) out
  let q := put (scalarEdgeStore next out) 3 (marks u)
  let r := put (put (scalarEdgeStore tail out) 3 (marks u)) 4 (marks v)
  have A := readScalarEndpoint_runs 3 (by decide) (by decide) s next u
    (by change scalarEdge (u,v)++tail = _; simp only [scalarEdge,next,List.append_assoc]) rfl
  have before : put (put s 0 next) 3 (marks u) = q := by
    funext j
    fin_cases j <;> rfl
  rw [before] at A
  have B := readScalarEndpoint_runs 4 (by decide) (by decide) q tail v rfl rfl
  have after : put (put q 0 tail) 4 (marks v) = r := by
    funext j
    fin_cases j <;> rfl
  rw [after] at B
  let regs : Fin 3 → Nat := ![u,v,0]
  have hreg : ∀ j : Fin 3, r (![3,4,5] j) = marks (regs j) := by
    intro j
    fin_cases j <;> rfl
  have hM : ∀ j : Fin 3, regs j ≤ M := by
    intro j
    fin_cases j
    · exact fits.1
    · exact fits.2
    · exact Nat.zero_le M
  obtain ⟨t,ht,C⟩ := writeTruthRows_runs [[(0,true),(1,true)]] regs r hreg rfl rfl M hM (by
    intro c hc
    have eq := List.mem_singleton.mp hc
    subst c
    decide)
  have ht' : t ≤ 24*M+26 := by simpa only [List.length_cons,List.length_nil,Nat.zero_add,Nat.mul_one] using ht
  let wire := (numericRowWire (positiveRow u v)).reverse ++ out
  have hOut : put r 8 ((numericCNFWire ([[((![u,v,0] : Fin 3 → Nat) 0,true),
      ((![u,v,0] : Fin 3 → Nat) 1,true)]] : Emitter.RawCNF)).reverse ++ r 8) =
      put (put (scalarEdgeStore tail wire) 3 (marks u)) 4 (marks v) := by
    have exactWord : numericCNFWire ([[((![u,v,0] : Fin 3 → Nat) 0,true),
      ((![u,v,0] : Fin 3 → Nat) 1,true)]] : Emitter.RawCNF) =
        numericRowWire (positiveRow u v) := by
      change numericRowWire (positiveRow u v) ++ [] = _
      exact List.append_nil _
    rw [exactWord]
    funext j
    fin_cases j <;> rfl
  change (writeTruthRows [[(0,true),(1,true)]]).Run r t
    (put r 8 ((numericCNFWire ([[((![u,v,0] : Fin 3 → Nat) 0,true),
      ((![u,v,0] : Fin 3 → Nat) 1,true)]] : Emitter.RawCNF)).reverse ++ r 8)) at C
  rw [hOut] at C
  let d := put (put (scalarEdgeStore tail wire) 3 (marks u)) 4 (marks v)
  have D := clear_run (3 : Bank 12) d
  change (clear (3 : Bank 12)).Run d (3*(d 3).length+1) (put d 3 []) at D
  have ed : put d 3 [] = put (scalarEdgeStore tail wire) 4 (marks v) := by
    funext j
    fin_cases j <;> rfl
  rw [ed,show d 3 = marks u from rfl,marks_len] at D
  have E := clear_run (4 : Bank 12) (put (scalarEdgeStore tail wire) 4 (marks v))
  simp only [put_here,marks_len,put_again] at E
  have eE : put (scalarEdgeStore tail wire) 4 [] = scalarEdgeStore tail wire := by
    funext j
    fin_cases j <;> rfl
  rw [eE] at E
  exact ⟨(2*u+8)+((2*v+8)+(t+((3*u+1)+(3*v+1)))),by change u ≤ M ∧ v ≤ M at fits; omega,
    Block.seq_run A (Block.seq_run B (Block.seq_run C (Block.seq_run D E)))⟩

def convertScalarEdges : Block 12 := Block.loop (nonempty 0) scalarEdgeStep

/-- Reverse-accumulate exactly the numeric records of the physically
supplied positive scalar table. Duplicate rows, if present, are not
silently dropped. In the checked positive run the table is already deduped. -/
theorem convertScalarEdges_runs (es : List EdgeIds) (out : Word) (M : Nat)
    (fits : ∀ e ∈ es, e.1 ≤ M ∧ e.2 ≤ M) :
    ∃ t ≤ (52*M+61)*es.length+1,
      convertScalarEdges.Run (scalarEdgeStore (edgeFields es) out) t
        (scalarEdgeStore [] ((positiveRowsWire es).reverse ++ out)) := by
  induction es generalizing out with
  | nil =>
      have h : nonempty (0 : Bank 12) (tops (scalarEdgeStore [] out)) = false := rfl
      exact ⟨1,by simp,Block.loop_done h⟩
  | cons e es ih =>
      have first : edgeFields (e::es) = scalarEdge e ++ edgeFields es := by
        rw [edgeFields_eq_scalarEdges,edgeFields_eq_scalarEdges]
        rfl
      obtain ⟨u,hu,A⟩ := scalarEdgeStep_runs e (edgeFields es) out M (fits e List.mem_cons_self)
      obtain ⟨v,hv,B⟩ := ih ((numericRowWire (positiveRow e.1 e.2)).reverse ++ out)
        (fun r hr => fits r (List.mem_cons_of_mem _ hr))
      have go : nonempty (0 : Bank 12) (tops (scalarEdgeStore (scalarEdge e ++ edgeFields es) out)) = true := rfl
      have run := Block.loop_step go A B
      refine ⟨u+v+1,?_ ,?_⟩
      · rw [List.length_cons,Nat.mul_succ]
        omega
      · simpa only [convertScalarEdges,first,positiveRow_cons,List.reverse_append,List.append_assoc] using run

#print axioms convertScalarEdges_runs

end WidthPaper.ReductionComplete.Normalize
