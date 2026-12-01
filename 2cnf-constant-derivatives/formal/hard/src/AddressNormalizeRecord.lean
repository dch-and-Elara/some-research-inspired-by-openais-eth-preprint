import AddressSlotOutput
import AddressClauseSpec
import DenseCollectKeys

set_option autoImplicit false

namespace WidthPaper.ReductionComplete.Normalize

open FinalHard.Blocks ReadTwo

def localKeep (n : Nat) : Block 12 :=
  (changeOne 13 .pop).seq (branchFlags 12 6 (fun flags => emitSorted (selectedIndices n flags)))

def writeNormalizedClause : Block 12 :=
  Block.test high (Block.test low (localKeep 3) (localKeep 2))
    (Block.test low (localKeep 1) (localKeep 0))

theorem localKeep_runs (c : List RankedLiteral) (cap : c.length ≤ 3) (s : Store 12)
    (view : slotView c s) (flags : s 12 = comparisonFlags c)
    (b : Bool) (acc : Word) (head : s 13 = b::acc) (z₇ : s 7 = []) (z₁₁ : s 11 = []) (U : Nat)
    (limit : ∀ l ∈ c, l.2 ≤ U) :
    ∃ t ≤ 24*U+25+18, (localKeep c.length).Run s t
      (put (put s 12 []) 13 ((rankedClauseWord (canonicalLits c)).reverse++acc)) := by
  let is := selectedIndices c.length (comparisonFlags c)
  let mid := put s 13 acc
  let base := put mid 12 []
  have pop : (changeOne 13 .pop).Run s 2 mid := by
    simpa only [mid,head,StackOp.apply,List.tail_cons] using changeOne_run 13 .pop s
  have v : slotView c base := by
    intro i
    fin_cases i <;> exact view _
  have present (i : Fin 3) (hi : i ∈ is) : (slotLiteral c i).isSome = true := by
    rw [selectedIndices_present c cap i hi]
    rfl
  obtain ⟨u,hu,hr⟩ := emitSorted_runs is base c v z₇ z₁₁ present U limit
  have count : (canonicalLits c).length = is.length := by
    rw [← selectedIndices_exact c cap]
    have shape (xs : List (Fin 3)) (ok : ∀ i ∈ xs, (slotLiteral c i).isSome = true) :
        (xs.filterMap (slotLiteral c)).length = xs.length := by
      induction xs with
      | nil => rfl
      | cons i rest ih =>
        have hi := ok i List.mem_cons_self
        cases e : slotLiteral c i with
        | none => simp [e] at hi
        | some a =>
          simp only [List.filterMap_cons,e,List.length_cons,Nat.succ.injEq]
          exact ih (fun j hj => ok j (List.mem_cons_of_mem _ hj))
    exact shape is present
  have flags' : mid 12 = comparisonFlags c ++ [] := by simpa only [List.append_nil] using flags
  have hbranch := branchFlags_runs 12 (comparisonFlags c) [] mid _ flags'
    (fun flags => emitSorted (selectedIndices c.length flags)) u hr
  have range : is.length ≤ 3 := (selectedIndices_length c.length (comparisonFlags c)).trans cap
  refine ⟨2+(3*(comparisonFlags c).length+u),?_,?_⟩
  · have fl : (comparisonFlags c).length = 6 := by simp [comparisonFlags,comparisonPairs]
    have bu := Nat.mul_le_mul_left (8*U+6) range
    rw [fl]
    omega
  · have len : (comparisonFlags c).length = 6 := by simp [comparisonFlags,comparisonPairs]
    rw [len] at hbranch
    have tr := Block.seq_run pop hbranch
    have expand :
        put base 13 (((is.filterMap (slotLiteral c)).flatMap rankedLitWord).reverse ++
          (DenseInput.arityBits is.length).reverse ++ base 13) =
        put (put s 12 []) 13 ((rankedClauseWord (canonicalLits c)).reverse++acc) := by
      have sorted : is.filterMap (slotLiteral c) = canonicalLits c := selectedIndices_exact c cap
      have tail : base 13 = acc := rfl
      rw [sorted,← count,tail]
      simp only [rankedClauseWord,List.reverse_append,List.append_assoc]
      funext j
      fin_cases j <;> rfl
    rw [expand] at tr
    exact tr

theorem writeNormalizedClause_runs (c : List RankedLiteral) (cap : c.length ≤ 3)
    (s : Store 12) (view : slotView c s) (flags : s 12 = comparisonFlags c)
    (acc : Word) (head : s 13 = (c.length / 2 == 1)::acc) (lowbit : s 2 = [c.length % 2 == 1])
    (z₇ : s 7 = []) (z₁₁ : s 11 = []) (U : Nat) (limit : ∀ l ∈ c, l.2 ≤ U) :
    ∃ t ≤ 24*U+45, writeNormalizedClause.Run s t
      (put (put s 12 []) 13 ((rankedClauseWord (canonicalLits c)).reverse++acc)) := by
  obtain ⟨u,hu,run⟩ := localKeep_runs c cap s view flags _ acc head z₇ z₁₁ U limit
  have small : low (tops s) = (c.length % 2 == 1) := by simp [low,tops,lowbit]
  have large : high (tops s) = (c.length / 2 == 1) := by simp [high,tops,head]
  refine ⟨u+1+1,by omega,?_⟩
  have ar : c.length = 0 ∨ c.length = 1 ∨ c.length = 2 ∨ c.length = 3 := by omega
  rcases ar with e | e | e | e
  all_goals rw [e] at run small large
  · exact Block.test_no large (Block.test_no small run)
  · exact Block.test_no large (Block.test_yes small run)
  · exact Block.test_yes large (Block.test_no small run)
  · exact Block.test_yes large (Block.test_yes small run)

#print axioms localKeep_runs
#print axioms writeNormalizedClause_runs

end WidthPaper.ReductionComplete.Normalize

