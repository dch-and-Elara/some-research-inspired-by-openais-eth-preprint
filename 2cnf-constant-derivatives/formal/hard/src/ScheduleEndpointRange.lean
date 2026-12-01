import ScheduleEndpointWrite

set_option autoImplicit false

namespace WidthPaper.ReductionComplete.Normalize

open FinalHard.Blocks StackWire ReadTwo FinalTail

open private WidthPaper.ReductionComplete.Normalize.endpointWire from ScheduleRectangleEdges

private abbrev assignments := WidthPaper.ReductionComplete.Normalize.endpointWire

def endpointRangeStore (count first : Nat) (out : Word) : Store 12 :=
  fun j => if j = 0 then marks count else if j = 3 then marks first else if j = 8 then out else []

private def endpointRangeAdvance (triple : Bool) : Block 12 :=
  (changeOne 0 .pop).seq ((changeOne 3 (.push true)).seq
    (if triple then (changeOne 3 (.push true)).seq (changeOne 3 (.push true)) else Block.skip))

private def endpointRangeStep (triple : Bool) : Block 12 :=
  (writeEndpoint 3 8 9).seq (endpointRangeAdvance triple)

private def stride (triple : Bool) : Nat := if triple then 3 else 1

private theorem endpointRangeStep_runs (triple : Bool) (n a : Nat) (out : Word) :
    ∃ t ≤ 12*a+14,
      (endpointRangeStep triple).Run (endpointRangeStore (n+1) a out) t
        (endpointRangeStore n (a+stride triple) ((ordinalField a).reverse++out)) := by
  let w := (ordinalField a).reverse++out
  let pre := endpointRangeStore (n+1) a out
  let q := endpointRangeStore (n+1) a w
  have A := writeEndpoint_runs (3 : Bank 12) 8 9 (by decide) (by decide) (by decide) pre a rfl rfl
  have fmt : put pre 8 ((ordinalField a).reverse++pre 8) = q := by
    funext j
    fin_cases j <;> rfl
  rw [fmt] at A
  have B := changeOne_run (0 : Bank 12) .pop q
  have bp : put q 0 (StackOp.apply .pop (q 0)) = endpointRangeStore n a w := by
    funext j
    fin_cases j <;> rfl
  rw [bp] at B
  have push (b : Nat) :
      (changeOne (3 : Bank 12) (.push true)).Run (endpointRangeStore n b w) 2
        (endpointRangeStore n (b+1) w) := by
    have h := changeOne_run (3 : Bank 12) (.push true) (endpointRangeStore n b w)
    have eq : put (endpointRangeStore n b w) 3
        (StackOp.apply (.push true) (endpointRangeStore n b w 3)) = endpointRangeStore n (b+1) w := by
      funext j
      fin_cases j <;> rfl
    rwa [eq] at h
  cases triple
  · exact ⟨_,by omega,Block.seq_run A (Block.seq_run B (Block.seq_run (push a) (Block.skip_run _)))⟩
  · exact ⟨_,by omega,Block.seq_run A
      (Block.seq_run B (Block.seq_run (push a) (Block.seq_run (push (a+1)) (push (a+2)))))⟩

def endpointRange (triple : Bool) : Block 12 := Block.loop (nonempty 0) (endpointRangeStep triple)

private def rangeFrom (triple : Bool) : Nat → Nat → List Nat
  | 0, _ => []
  | n+1, a => a::rangeFrom triple n (a+stride triple)

private theorem rangeFrom_exact (triple : Bool) (n a : Nat) :
    rangeFrom triple n a = (List.range n).map (fun i => a+stride triple*i) := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    rw [rangeFrom,ih,List.range_succ_eq_map,List.map_cons,List.map_map,Nat.mul_zero,Nat.add_zero]
    congr 1
    apply List.map_congr_left
    intro i _
    simp only [Function.comp_apply,Nat.mul_succ]
    ac_rfl

private theorem endpointRange_runs_aux (triple : Bool) (n a M : Nat) (out : Word)
    (fit : a+stride triple*n ≤ M) :
    ∃ t ≤ (12*M+15)*n+1,
      (endpointRange triple).Run (endpointRangeStore n a out) t
        (endpointRangeStore 0 (a+stride triple*n) ((assignments (rangeFrom triple n a)).reverse++out)) := by
  induction n generalizing a out with
  | zero =>
    have h : nonempty 0 (tops (endpointRangeStore 0 a out)) = false := rfl
    simpa only [Nat.mul_zero,Nat.zero_add,Nat.add_zero,rangeFrom,List.reverse_nil,List.nil_append] using
      (show ∃ t ≤ 1, (endpointRange triple).Run (endpointRangeStore 0 a out) t (endpointRangeStore 0 a out)
        from ⟨1,le_rfl,Block.loop_done h⟩)
  | succ n ih =>
    have move : a+stride triple+stride triple*n = a+stride triple*(n+1) := by rw [Nat.mul_succ]; ac_rfl
    obtain ⟨t,ht,A⟩ := endpointRangeStep_runs triple n a out
    obtain ⟨u,hu,B⟩ := ih (a+stride triple) ((ordinalField a).reverse++out) (by rw [move]; exact fit)
    have next : nonempty 0 (tops (endpointRangeStore (n+1) a out)) = true := rfl
    have run := Block.loop_step next A B
    rw [move] at run
    refine ⟨t+u+1,?_,?_⟩
    · rw [Nat.mul_succ]
      omega
    · simpa only [endpointRange,rangeFrom,WidthPaper.ReductionComplete.Normalize.endpointWire,List.flatMap_cons,List.reverse_append,List.append_assoc] using run

/-- Write the consecutive IDs used for first markers and paths. -/
theorem endpointConsecutive_runs (n a M : Nat) (out : Word) (fit : a+n ≤ M) :
    ∃ t ≤ (12*M+15)*n+1,
      (endpointRange false).Run (endpointRangeStore n a out) t
        (endpointRangeStore 0 (a+n) ((assignments (ids a n)).reverse++out)) := by
  simpa only [rangeFrom_exact,stride,if_false,Bool.false_eq_true,Nat.one_mul,ids] using
    endpointRange_runs_aux false n a M out (by simpa [stride] using fit)

/-- Write the public triangle representatives, taking every third ID. -/
theorem endpointPublic_runs (n M : Nat) (out : Word) (fit : 3*n ≤ M) :
    ∃ t ≤ (12*M+15)*n+1,
      (endpointRange true).Run (endpointRangeStore n 0 out) t
        (endpointRangeStore 0 (3*n) ((assignments (publicIds n)).reverse++out)) := by
  simpa only [rangeFrom_exact,stride,if_true,Nat.zero_add,publicIds] using
    endpointRange_runs_aux true n 0 M out (by simpa [stride] using fit)

#print axioms endpointConsecutive_runs
#print axioms endpointPublic_runs

end WidthPaper.ReductionComplete.Normalize
