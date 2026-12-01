import ScheduleEdgeLexRow

set_option autoImplicit false

namespace WidthPaper.ReductionComplete.Normalize

open ReadTwo FinalHard.Blocks StackWire FinalTail

abbrev lexMain := firstBanks 26 2
abbrev lexLimits := nextBanks 26 2

def lexLimitsStore (rows N : Nat) : Store 2 :=
  fun j => if j = 0 then marks rows else if j = 1 then marks N else []

def edgeLexFrame (wire : Word) (rows inner a b count N : Nat) (out : Word) : Store 30 :=
  twoStores (twoStores (edgeLexStore wire inner a b count out) (fun _ : Bank 12 => []))
    (lexLimitsStore rows N)

def edgeLexOuterStep : Block 30 :=
  (copyForward (lexLimits 1) (lexMain (lexControl 0)) (lexLimits 2)).seq
    ((liftBlock lexMain edgeLexRow).seq
      ((clear (lexMain (lexControl 4))).seq
        ((changeOne (lexMain (lexControl 3)) (.push true)).seq
          (changeOne (lexLimits 0) .pop))))

def edgeLexAll : Block 30 := Block.loop (nonempty (lexLimits 0)) edgeLexOuterStep

def lexEdges (es : List EdgeIds) (a rows N : Nat) : List EdgeIds :=
  (ids a rows).flatMap fun i => lexRow es i 0 N

private theorem lexEdges_succ (es : List EdgeIds) (a rows N : Nat) :
    lexEdges es a (rows+1) N = lexRow es a 0 N ++ lexEdges es (a+1) rows N := by
  have h : ids a (rows+1) = a::ids (a+1) rows := by
    simp only [ids,List.range_succ_eq_map,List.map_cons,List.map_map,Nat.add_zero]
    congr 1
    apply List.map_congr_left
    intro i _
    change a+(i+1) = a+1+i
    omega
  simp only [lexEdges,h,List.flatMap_cons]

def edgeLexPerRow (N bytes rows : Nat) : Nat :=
  (edgeLexCost N bytes rows+1)*N+9*N+8

theorem edgeLexOuterStep_runs (es : List EdgeIds) (rows a N count : Nat) (out : Word)
    (bounded : ∀ e ∈ es, e.1 ≤ N ∧ e.2 ≤ N) (ha : a ≤ N) :
    let wire := positiveRowsWire es
    let row := lexRow es a 0 N
    ∃ t ≤ edgeLexPerRow N wire.length es.length,
      edgeLexOuterStep.Run (edgeLexFrame wire (rows+1) 0 a 0 count N out) t
        (edgeLexFrame wire rows 0 (a+1) 0 (count+row.length) N ((edgeFields row).reverse++out)) := by
  dsimp only
  let wire := positiveRowsWire es
  let row := lexRow es a 0 N
  let count' := count+row.length
  let out' := (edgeFields row).reverse++out
  let s := edgeLexFrame wire (rows+1) 0 a 0 count N out
  let q := edgeLexFrame wire (rows+1) N a 0 count N out
  let r := edgeLexFrame wire (rows+1) 0 a N count' N out'
  let u := edgeLexFrame wire (rows+1) 0 a 0 count' N out'
  let v := edgeLexFrame wire (rows+1) 0 (a+1) 0 count' N out'
  have W0 (k : Nat) : put (edgeLexStore wire 0 a 0 count out) 0 (marks k) =
      edgeLexStore wire k a 0 count out := by
    funext j
    fin_cases j <;> rfl
  have A := copyForward_runs (lexLimits 1) (lexMain (lexControl 0)) (lexLimits 2)
    (by decide) (by decide) (by decide) s (by rfl)
  have aEq : put s (lexMain (lexControl 0)) (s (lexLimits 1)++s (lexMain (lexControl 0))) = q := by
    rw [show s (lexLimits 1)++s (lexMain (lexControl 0)) = marks N from List.append_nil _]
    unfold s
    rw [edgeLexFrame,twoStores_put_first,twoStores_put_first,W0]
    rfl
  rw [show s (lexLimits 1) = marks N from rfl,marks_len] at A
  change (copyForward (lexLimits 1) (lexMain (lexControl 0)) (lexLimits 2)).Run s
    (6*N+2) (put s (lexMain (lexControl 0)) (s (lexLimits 1)++s (lexMain (lexControl 0)))) at A
  rw [aEq] at A
  obtain ⟨k,hk,B⟩ := edgeLexRow_runs es N a 0 count N out bounded ha (by omega)
  simp only [Nat.zero_add] at B
  have B' : (liftBlock lexMain edgeLexRow).Run q k r :=
    lift_first_run (lexLimitsStore (rows+1) N) B
  have C := clear_run (lexMain (lexControl 4)) r
  have cEq : put r (lexMain (lexControl 4)) [] = u := by
    unfold r
    rw [edgeLexFrame,twoStores_put_first,twoStores_put_first]
    congr 2
    funext j
    fin_cases j <;> rfl
  rw [show r (lexMain (lexControl 4)) = marks N from rfl,marks_len,cEq] at C
  have D := changeOne_run (lexMain (lexControl 3)) (.push true) u
  have dEq : put u (lexMain (lexControl 3)) (StackOp.apply (.push true) (u (lexMain (lexControl 3)))) = v := by
    rw [show StackOp.apply (.push true) (u (lexMain (lexControl 3))) = marks (a+1) from rfl]
    unfold u
    rw [edgeLexFrame,twoStores_put_first,twoStores_put_first]
    congr 2
    funext j
    fin_cases j <;> rfl
  rw [dEq] at D
  have E := changeOne_run (lexLimits 0) .pop v
  have eEq : put v (lexLimits 0) (StackOp.apply .pop (v (lexLimits 0))) =
      edgeLexFrame wire rows 0 (a+1) 0 count' N out' := by
    rw [show StackOp.apply .pop (v (lexLimits 0)) = marks rows from rfl]
    unfold v
    rw [edgeLexFrame,twoStores_put_next]
    congr 1
    funext j
    fin_cases j <;> rfl
  rw [eEq] at E
  exact ⟨_,by unfold edgeLexPerRow; omega,
    Block.seq_run A (Block.seq_run B' (Block.seq_run C (Block.seq_run D E)))⟩

/-- Enumeration in lexicographic order tests each pair against the full input
tape. Repeated rows therefore contribute one physical output record. -/
theorem edgeLexAll_runs (es : List EdgeIds) (rows a N count : Nat) (out : Word)
    (bounded : ∀ e ∈ es, e.1 ≤ N ∧ e.2 ≤ N) (ha : a+rows ≤ N) :
    let wire := positiveRowsWire es
    let sorted := lexEdges es a rows N
    ∃ t ≤ (edgeLexPerRow N wire.length es.length+1)*rows+1,
      edgeLexAll.Run (edgeLexFrame wire rows 0 a 0 count N out) t
        (edgeLexFrame wire 0 0 (a+rows) 0 (count+sorted.length) N
          ((edgeFields sorted).reverse++out)) := by
  dsimp only
  induction rows generalizing a count out with
  | zero =>
    have off : nonempty (lexLimits 0) (tops (edgeLexFrame (positiveRowsWire es) 0 0 a 0 count N out)) =
        false := rfl
    rw [Nat.mul_zero,Nat.add_zero,show lexEdges es a 0 N = [] from rfl]
    exact ⟨1,le_rfl,Block.loop_done off⟩
  | succ rows ih =>
    let front := lexRow es a 0 N
    obtain ⟨u,hu,A⟩ := edgeLexOuterStep_runs es rows a N count out bounded (by omega)
    obtain ⟨v,hv,B⟩ := ih (a+1) (count+front.length) ((edgeFields front).reverse++out) (by omega)
    have on : nonempty (lexLimits 0) (tops (edgeLexFrame (positiveRowsWire es) (rows+1) 0 a 0 count N out)) =
        true := rfl
    have run := Block.loop_step on A B
    rw [show a+1+rows = a+(rows+1) by omega] at run
    refine ⟨u+v+1,?_,?_⟩
    · rw [Nat.mul_succ]
      omega
    · rw [lexEdges_succ]
      simpa only [edgeLexAll,front,edgeFields_append,List.length_append,List.reverse_append,
        List.append_assoc,Nat.add_assoc] using run

#print axioms edgeLexOuterStep_runs
#print axioms edgeLexAll_runs

end WidthPaper.ReductionComplete.Normalize

