import DenseClauseVerdict
import DenseCollectKeys

set_option autoImplicit false

namespace WidthPaper.ReductionComplete.Normalize

open FinalHard.Blocks ReadTwo

def canonicalClauseSlots {n : Nat} (c : List (Literal n)) (tail acc : Word)
    (mark : Word) : Store 12 :=
  put (loadedClause (clauseState (DenseInput.clauseRecord c ++ tail) acc) c tail) 1 mark

theorem reduction_state {n : Nat} (c : List (Literal n)) (tail acc : Word)
    (s : Store 12) (h :
      ∀ j : Bank 12, j ≠ 1 →
        s j = loadedClause (clauseState (DenseInput.clauseRecord c++tail) acc) c tail j) :
    s = canonicalClauseSlots c tail acc (s 1) := by
  funext j
  by_cases eq : j = 1
  · subst j; simp [canonicalClauseSlots]
  · rw [canonicalClauseSlots,put_other _ eq,h j eq]

/-- Emit the present keys in record order, into a reversed physical
accumulator. No sign is used in this phase. -/
theorem emitClauseKeys_runs {n : Nat} (c : List (Literal n)) (cap : c.length ≤ 3)
    (tail acc mark : Word) :
    ∃ t ≤ 2*(DenseInput.clauseRecord c).length+12, ∃ out,
      emitClauseKeys.Run (canonicalClauseSlots c tail acc mark) t out ∧
      out 0 = tail ∧ out 13 = ((c.flatMap recordKey).reverse++acc) := by
  let D := fun (l : Literal n) => StackHeader.payload l.index.val
  have lhs (l : Literal n) : (D l).length ≤ (DenseInput.literalRecord l).length := by
    have w (x : Word) : x.length ≤ (StackLookup.field x).length := by
      induction x with
      | nil => simp [StackLookup.field]
      | cons b tail ih => simp only [StackLookup.field,List.length_cons]; omega
    exact (w _).trans (by simp [DenseInput.literalRecord,D])
  rcases c with _ | ⟨a,_ | ⟨b,_ | ⟨d,_ | ⟨e,rest⟩⟩⟩⟩
  · let s := canonicalClauseSlots (n:=n) [] tail acc mark
    let base := put s 13 acc
    have drop : (changeOne (k:=12) 13 .pop).Run s 2 base := by
      have rr := changeOne_run (k:=12) 13 .pop s
      simpa [base,s,canonicalClauseSlots,loadedClause,filled,afterHeader,clauseState,put,StackOp.apply,idBank,signBank] using rr
    have r := Block.test_no (cond:=low) (yes:=emitSlot 0) (s:=base)
      (by simp [low,tops,base,s,canonicalClauseSlots,loadedClause,afterHeader,clauseState,put]) (Block.skip_run base)
    have run := Block.test_no (cond:=high)
      (yes:=(changeOne 13 .pop).seq emitLarge)
      (by simp [high,tops,s,canonicalClauseSlots,loadedClause,afterHeader,clauseState,put]) (Block.seq_run drop r)
    exact ⟨5,by omega,base,run,rfl,put_here ..⟩
  · let s := canonicalClauseSlots [a] tail acc mark
    let base := put s 13 acc
    have drop : (changeOne (k:=12) 13 .pop).Run s 2 base := by
      have rr := changeOne_run (k:=12) 13 .pop s
      simpa [base,s,canonicalClauseSlots,loadedClause,filled,afterHeader,clauseState,put,StackOp.apply,idBank,signBank] using rr
    have aa := emitSlot_runs 0 a base (by simp [base,s,canonicalClauseSlots,loadedClause,filled,
      afterHeader,clauseState,idBank,signBank,put])
    have r := Block.test_yes (cond:=low) (no:=Block.skip)
      (by simp [low,tops,base,s,canonicalClauseSlots,loadedClause,filled,afterHeader,clauseState,idBank,signBank,put]) aa
    have run := Block.test_no (cond:=high)
      (yes:=(changeOne 13 .pop).seq emitLarge)
      (by simp [high,tops,s,canonicalClauseSlots,loadedClause,filled,afterHeader,clauseState,idBank,signBank,put]) (Block.seq_run drop r)
    refine ⟨2+(2*(D a).length+2+1)+1,?_,_,run,rfl,?_⟩
    · have h := lhs a
      simp only [DenseInput.clauseRecord,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.length_append]
      omega
    · simp [base,s,canonicalClauseSlots,loadedClause,filled,afterHeader,clauseState,put,idBank,signBank]
  · let s := canonicalClauseSlots [a,b] tail acc mark
    let base := put s 13 acc
    have drop : (changeOne (k:=12) 13 .pop).Run s 2 base := by
      have rr := changeOne_run (k:=12) 13 .pop s
      simpa [base,s,canonicalClauseSlots,loadedClause,filled,afterHeader,clauseState,put,StackOp.apply,idBank,signBank] using rr
    let sa := put (put base (idBank 0) []) 13 ((recordKey a).reverse++base 13)
    let sb := put (put sa (idBank 1) []) 13 ((recordKey b).reverse++sa 13)
    have aa := emitSlot_runs 0 a base (by simp [base,s,canonicalClauseSlots,loadedClause,filled,
      afterHeader,clauseState,idBank,signBank,put])
    have bb := emitSlot_runs 1 b sa (by simp [sa,base,s,canonicalClauseSlots,loadedClause,filled,
      afterHeader,clauseState,idBank,signBank,put])
    have r := Block.test_no (cond:=low) (yes:=emitSlot 2) (s:=sb)
      (by simp [low,tops,sb,sa,base,s,canonicalClauseSlots,loadedClause,filled,afterHeader,clauseState,idBank,signBank,put])
      (Block.skip_run sb)
    have run := Block.test_yes (cond:=high) (no:=(changeOne 13 .pop).seq emitSmall)
      (by simp [high,tops,s,canonicalClauseSlots,loadedClause,filled,afterHeader,clauseState,idBank,signBank,put])
      (Block.seq_run drop (Block.seq_run aa (Block.seq_run bb r)))
    refine ⟨2+(2*(D a).length+2+(2*(D b).length+2+2))+1,?_,sb,run,rfl,?_⟩
    · have ha := lhs a
      have hb := lhs b
      simp only [DenseInput.clauseRecord,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.length_append]
      omega
    · simp [sb,sa,base,s,canonicalClauseSlots,loadedClause,filled,afterHeader,clauseState,put,idBank,
        signBank,List.reverse_append,List.append_assoc]
  · let s := canonicalClauseSlots [a,b,d] tail acc mark
    let base := put s 13 acc
    have drop : (changeOne (k:=12) 13 .pop).Run s 2 base := by
      have rr := changeOne_run (k:=12) 13 .pop s
      simpa [base,s,canonicalClauseSlots,loadedClause,filled,afterHeader,clauseState,put,StackOp.apply,idBank,signBank] using rr
    let sa := put (put base (idBank 0) []) 13 ((recordKey a).reverse++base 13)
    let sb := put (put sa (idBank 1) []) 13 ((recordKey b).reverse++sa 13)
    have aa := emitSlot_runs 0 a base (by simp [base,s,canonicalClauseSlots,loadedClause,filled,
      afterHeader,clauseState,idBank,signBank,put])
    have bb := emitSlot_runs 1 b sa (by simp [sa,base,s,canonicalClauseSlots,loadedClause,filled,
      afterHeader,clauseState,idBank,signBank,put])
    have dd := emitSlot_runs 2 d sb (by simp [sb,sa,base,s,canonicalClauseSlots,loadedClause,filled,
      afterHeader,clauseState,idBank,signBank,put])
    have r := Block.test_yes (cond:=low) (no:=Block.skip)
      (by simp [low,tops,sb,sa,base,s,canonicalClauseSlots,loadedClause,filled,afterHeader,clauseState,idBank,signBank,put]) dd
    have run := Block.test_yes (cond:=high) (no:=(changeOne 13 .pop).seq emitSmall)
      (by simp [high,tops,s,canonicalClauseSlots,loadedClause,filled,afterHeader,clauseState,idBank,signBank,put])
      (Block.seq_run drop (Block.seq_run aa (Block.seq_run bb r)))
    refine ⟨2+(2*(D a).length+2+(2*(D b).length+2+(2*(D d).length+2+1)))+1,?_,_,run,rfl,?_⟩
    · have ha := lhs a
      have hb := lhs b
      have hd := lhs d
      simp only [DenseInput.clauseRecord,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.length_append]
      omega
    · simp [sb,sa,base,s,canonicalClauseSlots,loadedClause,filled,afterHeader,clauseState,put,idBank,
        signBank,List.reverse_append,List.append_assoc]
  · simp at cap

#print axioms emitClauseKeys_runs

end WidthPaper.ReductionComplete.Normalize

