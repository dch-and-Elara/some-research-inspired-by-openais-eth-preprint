import ScheduleSignedRing

set_option autoImplicit false

namespace WidthPaper.ReductionComplete.Normalize

open ReadTwo FinalHard.Blocks StackWire

private def signedRingFuel (B remaining : Nat) : Store 2 :=
  fun j => if j = 0 then marks B else if j = 1 then marks remaining else []

def allRingsStore (B remaining first : Nat) (out : Word) : Store 16 :=
  twoStores (signedRingStore 0 first first out) (signedRingFuel B remaining)

private def ringLeft := firstBanks 12 2
private def ringRight := nextBanks 12 2

private def advanceGroup : Block 12 := assignBank 3 5 9

private def allRingsStep : Block 16 :=
  (copyForward (ringRight 0) (ringLeft 0) (ringLeft 7)).seq
    ((liftBlock ringLeft signedRingBlock).seq
      ((liftBlock ringLeft advanceGroup).seq (changeOne (ringRight 1) .pop)))

private theorem allRingsStep_runs (B remaining first M : Nat) (out : Word)
    (fit : first+B ≤ M) :
    ∃ t ≤ (24*M+40)*B+9*M+9,
      allRingsStep.Run (allRingsStore B (remaining+1) first out) t
        (allRingsStore B remaining (first+B)
          ((numericCNFWire (signedRingRows B first first)).reverse++out)) := by
  let f := signedRingFuel B (remaining+1)
  let s := signedRingStore 0 first first out
  let a := signedRingStore B first first out
  let new := (numericCNFWire (signedRingRows B first first)).reverse++out
  let b := signedRingStore 0 (first+B) first new
  let c := signedRingStore 0 (first+B) (first+B) new
  have diff : ringLeft 0 ≠ ringLeft 7 := fun eq => (by decide : (0 : Bank 12) ≠ 7) (ringLeft.injective eq)
  have A := copyForward_runs (ringRight 0) (ringLeft 0) (ringLeft 7)
    (bank_groups_disjoint _ _).symm (bank_groups_disjoint _ _).symm diff (twoStores s f)
    ((twoStores_left s f 7).trans rfl)
  simp only [ringLeft,ringRight,twoStores_left,twoStores_right,twoStores_put_first,
    show f 0 = marks B from rfl,show s 0 = [] from rfl,marks_len,List.append_nil] at A
  have fmt : put s 0 (marks B) = a := by
    funext j
    fin_cases j <;> rfl
  rw [fmt] at A
  obtain ⟨u,hu,T⟩ := signedRingBlock_runs B first first M out ⟨fit,by omega⟩
  have T' : signedRingBlock.Run a u b := T
  have next := assignBank_runs (3 : Bank 12) 5 9 (by decide) (by decide) (by decide) b rfl
  simp only [show b 3 = marks (first+B) from rfl,show b 5 = marks first from rfl,marks_len] at next
  have form : put b 5 (marks (first+B)) = c := by
    funext j
    fin_cases j <;> rfl
  rw [form] at next
  have clear : put f 1 (StackOp.apply .pop (f 1)) = signedRingFuel B remaining := by
    funext j
    fin_cases j <;> rfl
  have last := changeOne_run (ringRight 1) .pop (twoStores c f)
  simp only [ringRight,twoStores_right,twoStores_put_next,clear] at last
  have run := Block.seq_run A (Block.seq_run (lift_first_run f T')
    (Block.seq_run (lift_first_run f next) last))
  have arith : (24*M+40)*B = (24*M+34)*B+6*B := by rw [← Nat.add_mul]
  refine ⟨_,?_,run⟩
  omega

def allRingRows (B : Nat) : Nat → Nat → Emitter.RawCNF
  | 0, _ => []
  | k+1, first => signedRingRows B first first++allRingRows B k (first+B)

def allRingsBlock : Block 16 := Block.loop (nonempty (ringRight 1)) allRingsStep

/-- Generate the implication rows for every vertex. All groups use the
same physical copy count and consecutive offsets. -/
theorem allRingsBlock_runs (B k first M : Nat) (out : Word) (fit : first+k*B ≤ M) :
    ∃ t ≤ ((24*M+40)*B+9*M+10)*k+1,
      allRingsBlock.Run (allRingsStore B k first out) t
        (allRingsStore B 0 (first+k*B) ((numericCNFWire (allRingRows B k first)).reverse++out)) := by
  induction k generalizing first out with
  | zero =>
    have flag : nonempty (ringRight 1) (tops (allRingsStore B 0 first out)) = false := by
      change (twoStores _ (signedRingFuel B 0) (ringRight 1)).head?.isSome = false
      rw [ringRight,twoStores_right]
      rfl
    simpa only [Nat.mul_zero,Nat.zero_add,Nat.zero_mul,Nat.add_zero,allRingRows,numericCNFWire,
      List.flatMap_nil,List.reverse_nil,List.nil_append] using
      (show ∃ t ≤ 1, allRingsBlock.Run (allRingsStore B 0 first out) t (allRingsStore B 0 first out)
        from ⟨1,le_rfl,Block.loop_done flag⟩)
  | succ k ih =>
    rw [Nat.succ_mul] at fit
    obtain ⟨u,hu,A⟩ := allRingsStep_runs B k first M out (by omega)
    obtain ⟨v,hv,C⟩ := ih (first+B) ((numericCNFWire (signedRingRows B first first)).reverse++out) (by omega)
    have flag : nonempty (ringRight 1) (tops (allRingsStore B (k+1) first out)) = true := by
      change (twoStores _ (signedRingFuel B (k+1)) (ringRight 1)).head?.isSome = true
      rw [ringRight,twoStores_right]
      rfl
    have run := Block.loop_step flag A C
    rw [show first+B+k*B = first+(k+1)*B by rw [Nat.succ_mul]; omega] at run
    refine ⟨u+v+1,?_,?_⟩
    · rw [Nat.mul_succ]
      omega
    · simpa only [allRingsBlock,allRingRows,numericCNFWire,List.flatMap_append,List.reverse_append,
        List.append_assoc] using run

#print axioms allRingsBlock_runs

end WidthPaper.ReductionComplete.Normalize

