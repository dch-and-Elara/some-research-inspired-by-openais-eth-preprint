import ScheduleEdgeLexFields

set_option autoImplicit false

namespace WidthPaper.ReductionComplete.Normalize

open ReadTwo FinalHard.Blocks StackWire FinalTail

private def edgeSeen : Tops 26 → Bool := nonempty (lexProbe 8)

private def edgeLexCore : Block 26 :=
  edgeLexLoad.seq ((liftBlock lexProbe edgeTest).seq
    ((Block.test edgeSeen (liftBlock lexControl writeEdgeScalars) Block.skip).seq
      (liftBlock lexProbe (clear 4 |>.seq (clear 5) |>.seq (changeOne 8 .pop)))))

def edgeLexStep : Block 26 := edgeLexCore.seq (liftBlock lexControl stepLexRight)

def edgeLexCost (M bytes rows : Nat) : Nat := 6*bytes+35*M+(24*M+101)*rows+45

private theorem clearProbe_runs (a b : Nat) (seen : Bool) :
    (clear 4 |>.seq (clear 5) |>.seq (changeOne 8 .pop) : Block 12).Run
      (edgeTestStore [] a b seen) (3*a+1+(3*b+1)+2) (fun _ : Bank 12 => []) := by
  let s := edgeTestStore [] a b seen
  let q := put s 4 []
  let r := put q 5 []
  have A := clear_run (4 : Bank 12) s
  rw [show s 4 = marks a from rfl,marks_len] at A
  have B := clear_run (5 : Bank 12) q
  rw [show q 5 = marks b from rfl,marks_len] at B
  have C := changeOne_run (8 : Bank 12) .pop r
  have f : put r 8 (StackOp.apply .pop (r 8)) = fun _ => [] := by
    funext j
    cases seen <;> fin_cases j <;> rfl
  rw [f] at C
  exact Block.seq_run (Block.seq_run A B) C

theorem edgeLexStep_runs (es : List EdgeIds) (n a b count M : Nat) (out : Word)
    (bound : ∀ e ∈ es, e.1 ≤ M ∧ e.2 ≤ M) (ha : a ≤ M) (hb : b ≤ M) :
    let present := es.contains (a,b)
    let chosen := if present then [(a,b)] else []
    ∃ t ≤ edgeLexCost M (positiveRowsWire es).length es.length,
      edgeLexStep.Run (twoStores (edgeLexStore (positiveRowsWire es) (n+1) a b count out) (fun _ : Bank 12 => [])) t
        (twoStores (edgeLexStore (positiveRowsWire es) n a (b+1) (count+chosen.length)
          ((edgeFields chosen).reverse++out)) (fun _ : Bank 12 => [])) := by
  dsimp only
  let wire := positiveRowsWire es
  let present := es.contains (a,b)
  let chosen := if present then [(a,b)] else []
  let q := edgeTestStore [] a b present
  let s := edgeLexStore wire (n+1) a b count out
  let w := (edgeFields chosen).reverse++out
  let z := edgeLexStore wire (n+1) a b (count+chosen.length) w
  have A := edgeLexLoad_runs wire (n+1) a b count out
  obtain ⟨u,hu,B⟩ := edgeTest_runs es a b M false bound
  rw [Bool.false_or] at B
  have probe : edgeSeen (tops (twoStores s q)) = present := by
    change (twoStores s q (lexProbe 8)).head?.isSome = present
    rw [twoStores_right]
    change (if present then [true] else []).head?.isSome = present
    cases present <;> rfl
  have C : ∃ v ≤ 8*a+8*b+23,
      (Block.test edgeSeen (liftBlock lexControl writeEdgeScalars) Block.skip).Run
        (twoStores s q) v (twoStores z q) := by
    cases h : present
    · have f : z = s := by simp [z,w,chosen,h,edgeFields,scalarStream,s]
      rw [f]
      exact ⟨2,by omega,Block.test_no (probe.trans h) (Block.skip_run _)⟩
    · have f : z = edgeLexStore wire (n+1) a b (count+1) ((edgeFields [(a,b)]).reverse++out) := by
        simp [z,w,chosen,h]
      rw [f]
      exact ⟨_,by omega,Block.test_yes (probe.trans h)
        (lift_first_run q (writeEdgeScalars_runs wire (n+1) a b count out))⟩
  obtain ⟨v,hv,C⟩ := C
  have run := Block.seq_run A (Block.seq_run (lift_next_run s B)
    (Block.seq_run C (lift_next_run z (clearProbe_runs a b present))))
  have D := lift_first_run (fun _ : Bank 12 => []) (stepLexRight_runs wire n a b (count+chosen.length) w)
  exact ⟨_,by dsimp only [edgeLexCost,wire]; omega,Block.seq_run run D⟩

def edgeLexRow : Block 26 := Block.loop (nonempty (lexControl 0)) edgeLexStep

def lexRow (es : List EdgeIds) (a b remaining : Nat) : List EdgeIds :=
  ((ids b remaining).map fun c => (a,c)).filter fun edge => es.contains edge

theorem lexRow_cons (es : List EdgeIds) (a b k : Nat) :
    lexRow es a b (k+1) =
      (if es.contains (a,b) then [(a,b)] else [])++lexRow es a (b+1) k := by
  have h : ids b (k+1) = b::ids (b+1) k := by
    simp only [ids,List.range_succ_eq_map,List.map_cons,List.map_map,Nat.add_zero]
    congr 1
    apply List.map_congr_left
    intro i _
    change b+(i+1) = b+1+i
    omega
  unfold lexRow
  rw [h,List.map_cons]
  rw [List.filter_cons]; split <;> rfl

theorem edgeFields_append (es fs : List EdgeIds) : edgeFields (es++fs) = edgeFields es++edgeFields fs := by
  simp only [edgeFields,scalarStream,List.flatMap_append]

theorem edgeLexRow_runs (es : List EdgeIds) (n a b count M : Nat) (out : Word)
    (bound : ∀ e ∈ es, e.1 ≤ M ∧ e.2 ≤ M) (ha : a ≤ M) (hb : b+n ≤ M) :
    ∃ t ≤ (edgeLexCost M (positiveRowsWire es).length es.length+1)*n+1,
      edgeLexRow.Run (twoStores (edgeLexStore (positiveRowsWire es) n a b count out) (fun _ : Bank 12 => [])) t
        (twoStores (edgeLexStore (positiveRowsWire es) 0 a (b+n) (count+(lexRow es a b n).length)
          ((edgeFields (lexRow es a b n)).reverse++out)) (fun _ : Bank 12 => [])) := by
  induction n generalizing b count out with
  | zero =>
    have off : nonempty (lexControl 0) (tops (twoStores (edgeLexStore (positiveRowsWire es) 0 a b count out)
        (fun _ : Bank 12 => []))) = false := rfl
    simpa only [Nat.zero_add,Nat.add_zero,Nat.mul_zero,show lexRow es a b 0 = [] from rfl,
      List.length_nil,show edgeFields [] = [] from rfl,List.reverse_nil,List.nil_append] using
      (show ∃ t ≤ 1, edgeLexRow.Run _ t _ from ⟨1,le_rfl,Block.loop_done off⟩)
  | succ n ih =>
    let front : List EdgeIds := if es.contains (a,b) then [(a,b)] else []
    let mid := (edgeFields front).reverse++out
    obtain ⟨u,hu,A⟩ := edgeLexStep_runs es n a b count M out bound ha (by omega)
    obtain ⟨v,hv,B⟩ := ih (b+1) (count+front.length) mid (by omega)
    have go : nonempty (lexControl 0) (tops (twoStores (edgeLexStore (positiveRowsWire es) (n+1) a b count out)
        (fun _ : Bank 12 => []))) = true := rfl
    have run := Block.loop_step go A B
    rw [show b+1+n = b+(n+1) by omega] at run
    refine ⟨u+v+1,?_,?_⟩
    · rw [Nat.mul_succ]
      omega
    · rw [lexRow_cons]
      simpa only [edgeLexRow,front,mid,edgeFields_append,List.length_append,List.reverse_append,
        List.append_assoc,Nat.add_assoc] using run

#print axioms edgeLexStep_runs
#print axioms edgeLexRow_runs

end WidthPaper.ReductionComplete.Normalize
