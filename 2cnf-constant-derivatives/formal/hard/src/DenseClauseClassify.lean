import DensePruneClause
import DenseConflictFlags

set_option autoImplicit false

namespace WidthPaper.ReductionComplete.Normalize

open FinalHard.Blocks

def classifyClause : Block 12 := readClause.seq (scanPairs.seq anyFlag)

/-- Actual classification of one raw clause. This includes the three
restore-and-compare calls and leaves all non-verdict registers intact. -/
theorem classifyClause_runs {n : Nat} (c : List (Literal n)) (cap : c.length ≤ 3)
    (tail acc : Word) :
    let input := DenseInput.clauseRecord c ++ tail
    let base := clauseState input acc
    let loaded := loadedClause base c tail
    ∃ t ≤ 17*(DenseInput.clauseRecord c).length+51,
      ∃ out : Store 12,
      classifyClause.Run base t out ∧
      ((tops out 1 == some true) = CNFTrace.tautological c) ∧
      ∀ j : Bank 12, j ≠ 1 → out j = loaded j := by
  dsimp only
  let input := DenseInput.clauseRecord c ++ tail
  let base := clauseState input acc
  let lc := loadedClause base c tail
  obtain ⟨t,ht,hr⟩ := readClause_runs base c cap tail rfl rfl
  obtain ⟨u,hu,hs⟩ := scanPairs_runs input tail acc c cap
  obtain ⟨v,hv,out,hy,result,kept⟩ := anyFlag_runs (put lc 1 (conflicts c)) (conflicts c) (put_here ..)
  have len : (conflicts c).length ≤ 3 := by
    rcases c with _ | ⟨a,_ | ⟨b,_ | ⟨d,rest⟩⟩⟩ <;> simp [conflicts]
  have run := Block.seq_run hr (Block.seq_run hs hy)
  rw [conflicts_exact c cap] at result
  exact ⟨t+(u+v),by omega,out,run,result,
    fun j h => (kept j h).trans (put_other _ h _)⟩

#print axioms classifyClause_runs

end WidthPaper.ReductionComplete.Normalize

