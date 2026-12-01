import ScheduleOuterCrownExact

set_option autoImplicit false

namespace WidthPaper.ReductionComplete.Normalize

open ReadTwo FinalHard.Blocks StackWire

private def outerFuel (top remaining : Nat) : Store 2 :=
  fun j => if j = 0 then marks top else if j = 1 then marks remaining else []

def outerCrownStore (start top remaining j : Nat) (out : Word) : Store 16 :=
  twoStores (outerRowStore 0 0 (top+j) (start+j) out) (outerFuel top remaining)

private def crownLeft := firstBanks 12 2
private def crownRight := nextBanks 12 2

def outerCrownStep : Block 16 :=
  (copyForward (crownRight 0) (crownLeft 0) (crownLeft 7)).seq
    ((liftBlock crownLeft outerRowBlock).seq
      ((liftBlock crownLeft ((clear 3).seq
        ((changeOne 4 (.push true)).seq (changeOne 5 (.push true))))).seq
          (changeOne (crownRight 1) .pop)))

private theorem outerCrownStep_runs (start top k j M : Nat) (out : Word)
    (size : top+j ≤ M ∧ start+j ≤ M) :
    ∃ t ≤ (28*M+75)*top+11,
      outerCrownStep.Run (outerCrownStore start top (k+1) j out) t
        (outerCrownStore start top k (j+1)
          ((numericCNFWire (outerRowEdges top 0 (top+j) (start+j))).reverse++out)) := by
  let outer := top+j
  let mate := start+j
  let f := outerFuel top (k+1)
  let s := outerRowStore 0 0 outer mate out
  let rev := (numericCNFWire (outerRowEdges top 0 outer mate)).reverse++out
  let a := outerRowStore top 0 outer mate out
  let b := outerRowStore 0 top outer mate rev
  let c := outerRowStore 0 0 outer mate rev
  let d := outerRowStore 0 0 (outer+1) mate rev
  let e := outerRowStore 0 0 (top+(j+1)) (start+(j+1)) rev
  have diff : crownLeft 0 ≠ crownLeft 7 := fun eq => (by decide : (0 : Bank 12) ≠ 7)
    (crownLeft.injective eq)
  have A := copyForward_runs (crownRight 0) (crownLeft 0) (crownLeft 7)
    (bank_groups_disjoint _ _).symm (bank_groups_disjoint _ _).symm diff (twoStores s f)
    ((twoStores_left s f 7).trans rfl)
  simp only [crownLeft,crownRight,twoStores_left,twoStores_right,twoStores_put_first,
    show f 0 = marks top from rfl,show s 0 = [] from rfl,marks_len,List.append_nil] at A
  have format : put s 0 (marks top) = a := by
    funext i
    fin_cases i <;> rfl
  rw [format] at A
  obtain ⟨u,hu,B⟩ := outerRowBlock_runs top 0 outer mate out M ⟨by omega,size⟩
  rw [Nat.zero_add] at B
  change outerRowBlock.Run a u b at B
  have C := clear_run (3 : Bank 12) b
  rw [show b 3 = marks top from rfl,marks_len,
    show put b 3 [] = c from funext fun i => by fin_cases i <;> rfl] at C
  have D : (changeOne 4 (.push true)).Run c 2 d := by
    have r := changeOne_run (4 : Bank 12) (.push true) c
    have fmt : put c 4 (StackOp.apply (.push true) (c 4)) = d := by
      funext i
      fin_cases i <;> rfl
    rwa [fmt] at r
  have E : (changeOne 5 (.push true)).Run d 2 e := by
    have r := changeOne_run (5 : Bank 12) (.push true) d
    have fmt : put d 5 (StackOp.apply (.push true) (d 5)) = e := by
      funext i
      fin_cases i <;> rfl
    rwa [fmt] at r
  have f' : put f 1 (StackOp.apply .pop (f 1)) = outerFuel top k := by
    funext i
    fin_cases i <;> rfl
  have P := changeOne_run (crownRight 1) .pop (twoStores e f)
  simp only [crownRight,twoStores_right,twoStores_put_next,f'] at P
  have now := Block.seq_run A (Block.seq_run (lift_first_run f B)
    (Block.seq_run (lift_first_run f (Block.seq_run C (Block.seq_run D E))) P))
  have ar : (28*M+75)*top = (28*M+66)*top+9*top := by rw [← Nat.add_mul]
  exact ⟨_,by omega,now⟩

def outerCrownBlock : Block 16 := Block.loop (nonempty (crownRight 1)) outerCrownStep

theorem outerCrownBlock_runs (start top r j M : Nat) (out : Word)
    (size : top+j+r ≤ M ∧ start+j+r ≤ M) :
    ∃ t ≤ ((28*M+75)*top+12)*r+1,
      outerCrownBlock.Run (outerCrownStore start top r j out) t
        (outerCrownStore start top 0 (j+r)
          ((numericCNFWire (outerNumeric start top r j)).reverse++out)) := by
  induction r generalizing j out with
  | zero =>
    have h : nonempty (crownRight 1) (tops (outerCrownStore start top 0 j out)) = false := by
      change (twoStores (outerRowStore _ _ _ _ _) (outerFuel _ _) (crownRight 1)).head?.isSome = false
      rw [crownRight,twoStores_right]
      rfl
    simpa only [outerNumeric,Nat.mul_zero,Nat.zero_add,Nat.add_zero,List.range_zero,List.map_nil,
      List.flatMap_nil,numericCNFWire,List.reverse_nil,List.nil_append] using
      (show ∃ t ≤ 1, outerCrownBlock.Run (outerCrownStore start top 0 j out) t (outerCrownStore start top 0 j out)
        from ⟨1,le_rfl,Block.loop_done h⟩)
  | succ r ih =>
    have p := size.1
    have q := size.2
    obtain ⟨u,hu,A⟩ := outerCrownStep_runs start top r j M out ⟨by omega,by omega⟩
    obtain ⟨v,hv,B⟩ := ih (j+1)
      ((numericCNFWire (outerRowEdges top 0 (top+j) (start+j))).reverse++out) ⟨by omega,by omega⟩
    have h : nonempty (crownRight 1) (tops (outerCrownStore start top (r+1) j out)) = true := by
      change (twoStores (outerRowStore _ _ _ _ _) (outerFuel _ _) (crownRight 1)).head?.isSome = true
      rw [crownRight,twoStores_right]
      rfl
    have all := Block.loop_step h A B
    rw [show j+1+r = j+(r+1) by omega] at all
    have ordered : outerNumeric start top (r+1) j =
        outerRowEdges top 0 (top+j) (start+j)++outerNumeric start top r (j+1) := by
      unfold outerNumeric
      rw [List.range_succ_eq_map,List.map_cons,List.map_map,Nat.add_zero,List.flatMap_cons]
      congr 1
      have eq : (fun x => j+(x+1)) = (fun x => j+1+x) := by funext x; omega
      change (((List.range r).map (fun x => j+(x+1))).flatMap _) =
        (((List.range r).map (fun x => j+1+x)).flatMap _)
      rw [eq]
    refine ⟨u+v+1,?_,?_⟩
    · rw [Nat.mul_succ]
      omega
    · simpa only [outerCrownBlock,ordered,numericCNFWire,List.flatMap_append,List.reverse_append,
        List.append_assoc] using all

#print axioms outerCrownBlock_runs

end WidthPaper.ReductionComplete.Normalize

