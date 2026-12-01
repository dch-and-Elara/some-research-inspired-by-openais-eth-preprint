import ScheduleEventClauseLoad
import ScheduleBagTriple
import DenseUnaryOrder

set_option autoImplicit false

namespace WidthPaper.ReductionComplete.Normalize

open ReadTwo FinalHard.Blocks StackWire

open private WidthPaper.ReductionComplete.Normalize.wireBagControl from ScheduleWireBagLoop

private abbrev ctrl := WidthPaper.ReductionComplete.Normalize.wireBagControl
private abbrev flag := eventScan (eventControl 12)

private def testClauseEvent : Block 86 :=
  liftBlock eventScan (liftBlock eventControl (compareUnaryAt 4 5 (by decide) (by decide) (by decide)))

private def chooseClauseTriangle : Block 86 :=
  Block.test (fun tops => tops flag == some true) (liftBlock eventOutput emitBagTriangle)
    (liftBlock eventOutput (clear 3))

def appendEventClause : Block 86 :=
  loadEventClause.seq (testClauseEvent.seq (chooseClauseTriangle.seq (changeOne flag .pop)))

theorem appendEventClause_runs (F : Emitter.RawCNF) (w t n : Nat) (out : Word) :
    let vs := clauseTriangleVertices w t F.length
    let s := twoStores (ctrl F 0 w t n out) (fun _ : Bank 58 => [])
    ∃ u ≤ 99*(w+t)+6*(n+out.length)+2*F.length+89,
      appendEventClause.Run (twoStores s (fun _ : Bank 12 => [])) u
        (twoStores s (triangleBagFieldStore 0 (n+vs.length) ((vertexRecords vs).reverse++out))) := by
  dsimp only
  let s₀ := ctrl F 0 w t n out
  let blank : Store 58 := fun _ => []
  let s := twoStores s₀ blank
  let bit := decide (t < F.length)
  let tmp := twoStores (put s₀ 12 [bit]) blank
  let p := triangleBagFieldStore (w+t) n out
  let vs := clauseTriangleVertices w t F.length
  let q := triangleBagFieldStore 0 (n+vs.length) ((vertexRecords vs).reverse++out)
  have A := loadEventClause_runs F w t n out
  obtain ⟨u,hu,B⟩ := compareUnaryAt_runs 4 5 (by decide) (by decide) (by decide) s₀ t F.length rfl rfl rfl rfl
  have B' : testClauseEvent.Run (twoStores s p) u (twoStores tmp p) :=
    lift_first_run p (lift_first_run blank B)
  have test : (tops (twoStores tmp p) flag == some true) = bit := by
    change (((twoStores tmp p) flag).head? == some true) = bit
    rw [show (twoStores tmp p) flag = [bit] from rfl]
    cases bit <;> rfl
  have C : ∃ v ≤ 93*(w+t)+65, chooseClauseTriangle.Run (twoStores tmp p) v (twoStores tmp q) := by
    by_cases h : t < F.length
    · have tf : bit = true := decide_eq_true h
      have rr := emitBagTriangle_runs (w+t) n out
      have yes : emitBagTriangle.Run p (93*(w+t)+64) q := by
        simpa only [p,q,vs,clauseTriangleVertices,if_pos h,List.length_cons,List.length_nil] using rr
      exact ⟨_,by omega,Block.test_yes (test.trans tf) (lift_next_run tmp yes)⟩
    · have tf : bit = false := decide_eq_false_iff_not.mpr h
      have rr := clear_run (3 : Bank 12) p
      have pv : p 3 = marks (w+t) := rfl
      have z : put p 3 [] = q := by
        simp only [q,vs,clauseTriangleVertices,if_neg h,List.length_nil,Nat.add_zero,
          show vertexRecords [] = [] from rfl,List.reverse_nil,List.nil_append]
        funext j
        fin_cases j <;> rfl
      rw [pv,marks_len,z] at rr
      exact ⟨_,by omega,Block.test_no (test.trans tf) (lift_next_run tmp rr)⟩
  obtain ⟨v,hv,C⟩ := C
  have D := changeOne_run flag .pop (twoStores tmp q)
  have reset : put (twoStores tmp q) flag (StackOp.apply .pop ((twoStores tmp q) flag)) =
      twoStores s q := by
    rw [show (twoStores tmp q) flag = [bit] from rfl,StackOp.apply,List.tail_cons]
    unfold flag tmp
    rw [twoStores_put_first,twoStores_put_first,put_again,← show s₀ 12 = [] from rfl,put_same]
  rw [reset] at D
  have cap : min t F.length ≤ F.length := Nat.min_le_right _ _
  exact ⟨_,by omega,Block.seq_run A (Block.seq_run B' (Block.seq_run C D))⟩

def triangleEvent : Block 86 := (liftBlock eventScan eligibleWireBagLoop).seq appendEventClause

def triangleEventBudget (M bytes rows w t : Nat) : Nat :=
  13*(wireBagCycleBudget M bytes rows t ((18*M+15)*w)*w+1)+99*(w+t)+2*rows+89

/-- Materialize one complete triangle event bag using the actual truth-row
scan, the event comparison and the physical vertex writer. -/
theorem triangleEvent_runs (F : Emitter.RawCNF) (w t M : Nat)
    (short : ∀ row ∈ F, row.length ≤ 3) (bounded : ∀ row ∈ F, ∀ p ∈ row, p.1 ≤ M) (cap : w ≤ M) :
    let vs := selectedWireVertices F t 0 w
    let b := numericTriangleBag w t F
    ∃ u ≤ triangleEventBudget M (numericCNFWire F).length F.length w t,
      triangleEvent.Run (twoStores (twoStores (ctrl F w 0 t 0 []) (fun _ : Bank 58 => []))
        (fun _ : Bank 12 => [])) u
        (twoStores (twoStores (ctrl F 0 w t vs.length (vertexRecords vs).reverse) (fun _ : Bank 58 => []))
          (triangleBagFieldStore 0 b.length (vertexRecords b).reverse)) := by
  dsimp only
  let vs := selectedWireVertices F t 0 w
  let c := clauseTriangleVertices w t F.length
  let b := numericTriangleBag w t F
  let V := (18*M+15)*w
  obtain ⟨u,hu,A⟩ := eligibleWireBagLoop_runs F w 0 t 0 M V [] short bounded (by omega) (by simp [V])
  simp only [Nat.zero_add,List.append_nil] at A
  have n := grow_on_bank A (eventControl 7)
  have p := grow_on_bank A (eventControl 8)
  change (marks vs.length).length ≤ 0+u at n
  change (vertexRecords vs).reverse.length ≤ 0+u at p
  simp only [marks_len,List.length_reverse,Nat.zero_add] at n p
  obtain ⟨v,hv,B⟩ := appendEventClause_runs F w t vs.length (vertexRecords vs).reverse
  have fmt : triangleBagFieldStore 0 (vs.length+c.length)
      ((vertexRecords c).reverse++(vertexRecords vs).reverse) =
        triangleBagFieldStore 0 b.length (vertexRecords b).reverse := by
    rw [show b = vs++c from numericTriangleBag_split F w t]
    simp only [List.length_append,vertexRecords,scalarStream,List.map_append,List.flatMap_append,List.reverse_append]
  rw [fmt] at B
  refine ⟨u+v,?_,Block.seq_run (lift_first_run (fun _ : Bank 12 => []) A) B⟩
  change u ≤ wireBagCycleBudget M (numericCNFWire F).length F.length t V*w+1 at hu
  simp only [List.length_reverse] at hv
  unfold triangleEventBudget
  change u+v ≤ 13*(wireBagCycleBudget M (numericCNFWire F).length F.length t V*w+1)+99*(w+t)+2*F.length+89
  omega

#print axioms appendEventClause_runs
#print axioms triangleEvent_runs

end WidthPaper.ReductionComplete.Normalize

