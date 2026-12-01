import DenseWriteRankField

set_option autoImplicit false

namespace WidthPaper.ReductionComplete.Normalize

open FinalHard.Blocks ReadTwo

def lookupScratch : List (Bank 12) := [0,1,2,3,4,6,7,8,9]

/-- Drain the lookup's touched scratch after emitting the field to make
the next occurrence independent of how early its lookup halted. -/
def backfillLiteral : Block 12 := writeStoredLiteral.seq (clearSlots lookupScratch)

private theorem bank_growth {k : Nat} {B : Block k} {q : Fin B.states}
    {s out : Store k} {t : Nat} (h : B.Exec q s t out) (i : Bank k) :
    (out i).length ≤ (s i).length+t := by
  induction h with
  | done _ => omega
  | @step q q' s op t out h r ih =>
    have bound : ((op i).apply (s i)).length ≤ (s i).length+1 := by
      cases op i with
      | keep => exact Nat.le_succ _
      | push b => exact le_rfl
      | pop =>
        cases s i with
        | nil => decide
        | cons b xs => change xs.length ≤ xs.length+1+1; omega
    change (out i).length ≤ ((op i).apply (s i)).length+t at ih
    omega

private theorem sum_bounds (xs : List (Bank 12)) (z : Store 12) (n : Nat)
    (h : ∀ i ∈ xs, (z i).length ≤ n) :
    (xs.map fun i => (z i).length).sum ≤ xs.length*n := by
  induction xs with
  | nil => simp
  | cons i is ih =>
    have a := h i (by simp)
    have b := ih (fun j hj => h j (by simp [hj]))
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.add_mul,Nat.one_mul]
    omega

theorem backfillLiteral_runs (s : SAT3) (c : List (Literal s.n)) (hc : c ∈ s.clauses)
    (good : CNFTrace.tautological c = false) (lit : Literal s.n) (hl : lit ∈ c)
    (outside : Store 12) (sign : outside 9 = [lit.sign]) :
    let K := (Emitter.usedIDs (CanonicalTrace.prune s)).idxOf lit.index
    let table := DenseTable.rowWire (DenseRank.sparseKeys s) 0
    let key := StackHeader.payload lit.index.val
    ∃ t ≤ 28*(9*table.length+25*key.length+2*K+36)+27*(key.length+1)+10, ∃ z,
      backfillLiteral.Run (rankRegisters outside table key) t z ∧
      z 13 = (signedRankField lit.sign K).reverse++outside 13 ∧
      z 5 = table ∧ (∀ j ∈ lookupScratch, z j = []) ∧
      ∀ j : Bank 12, 10 ≤ j.val → j.val ≤ 12 → z j = outside j := by
  dsimp only
  let tab := DenseTable.rowWire (DenseRank.sparseKeys s) 0
  let key := StackHeader.payload lit.index.val
  let K := (Emitter.usedIDs (CanonicalTrace.prune s)).idxOf lit.index
  let start := rankRegisters outside tab key
  obtain ⟨t,ht,z,run,val,h5,untouched⟩ := writeStoredLiteral_runs s c hc good lit hl outside sign
  have initial : ∀ j ∈ lookupScratch, (start j).length ≤ key.length+1 := by
    intro j hj
    fin_cases j <;> first
      | exact False.elim ((by decide : _ ∉ lookupScratch) hj)
      | change (outside 9).length ≤ key.length+1
        rw [sign,List.length_singleton]
        omega
      | change key.length ≤ key.length+1
        exact Nat.le_succ _
      | change 0 ≤ key.length+1
        exact Nat.zero_le _
  have cap (j : Bank 12) (h : j ∈ lookupScratch) : (z j).length ≤ key.length+1+t := by
    have w := bank_growth run j
    change (z j).length ≤ (start j).length+t at w
    exact w.trans (Nat.add_le_add_right (initial j h) t)
  have many := sum_bounds lookupScratch z (key.length+1+t) cap
  obtain ⟨u,hu,cleared⟩ := clearSlots_runs lookupScratch z
  refine ⟨t+u,?_,_,Block.seq_run run cleared,?_,?_,?_,?_⟩
  · change _ ≤ 28*(9*tab.length+25*key.length+2*K+36)+27*(key.length+1)+10
    change t ≤ 9*tab.length+25*key.length+2*K+36 at ht
    change u ≤ 3*(lookupScratch.map fun j => (z j).length).sum+9+1 at hu
    change _ ≤ 9*(key.length+1+t) at many
    omega
  · exact val
  · exact h5
  · intro j h
    simp [clearState,h]
  · intro j low high
    have hn : j ∉ lookupScratch := by
      fin_cases j <;> first | decide | contradiction
    simpa only [clearState,if_neg hn] using untouched j low high

#print axioms backfillLiteral_runs

end WidthPaper.ReductionComplete.Normalize

