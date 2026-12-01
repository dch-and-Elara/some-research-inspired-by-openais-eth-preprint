import DenseBackfillLiteral
import DenseClauseClassify

set_option autoImplicit false

namespace WidthPaper.ReductionComplete.Normalize

open FinalHard.Blocks ReadTwo StackWire

def clauseBank : Bank 12 ↪ Bank 26 :=
  ⟨fun j => ⟨j.val,by have h := j.isLt; omega⟩,
    fun _ _ h => Fin.ext (congrArg (fun j : Bank 26 => j.val) h)⟩

def rankBank : Bank 12 ↪ Bank 26 :=
  ⟨fun j => ⟨14+j.val,by have h := j.isLt; omega⟩,by
    intro i j e
    have h := congrArg (fun j : Bank 26 => j.val) e
    change 14+i.val = 14+j.val at h
    exact Fin.ext (by omega)⟩

def clauseAndRanks (a b : Store 12) : Store 26 := fun j =>
  if h : j.val < 14 then a ⟨j.val,h⟩ else b ⟨j.val-14,by have lt := j.isLt; omega⟩

@[simp] theorem clauseAndRanks_left (a b : Store 12) (j : Bank 12) :
    clauseAndRanks a b (clauseBank j) = a j := by
  have h : (clauseBank j).val < 14 := j.isLt
  unfold clauseAndRanks
  rw [dif_pos h]
  rfl

@[simp] theorem clauseAndRanks_right (a b : Store 12) (j : Bank 12) :
    clauseAndRanks a b (rankBank j) = b j := by
  have h : ¬(rankBank j).val < 14 := by
    change ¬14+j.val < 14
    omega
  unfold clauseAndRanks
  rw [dif_neg h]
  exact congrArg b (Fin.ext (by
    change 14+j.val-14 = j.val
    omega))

theorem placed_left (a a' b : Store 12) :
    liftStore clauseBank (clauseAndRanks a b) a' = clauseAndRanks a' b := by
  funext j
  by_cases h : j.val < 14
  · let p : Bank 12 := ⟨j.val,h⟩
    have e : clauseBank p = j := rfl
    rw [← e,liftStore_at,clauseAndRanks_left]
  · have empty : location clauseBank j = none := by
      cases e : location clauseBank j with
      | none => rfl
      | some p =>
        have eq := location_some clauseBank e
        exact False.elim (h (eq ▸ p.isLt))
    simp only [liftStore,empty,Option.map_none,Option.getD_none,clauseAndRanks,dif_neg h]

theorem placed_right (a b b' : Store 12) :
    liftStore rankBank (clauseAndRanks a b) b' = clauseAndRanks a b' := by
  funext j
  by_cases h : j.val < 14
  · have empty : location rankBank j = none := by
      cases e : location rankBank j with
      | none => rfl
      | some p =>
        have eq := congrArg (fun j : Bank 26 => j.val) (location_some rankBank e)
        change 14+p.val = j.val at eq
        omega
    simp only [liftStore,empty,Option.map_none,Option.getD_none,clauseAndRanks,dif_pos h]
  · let p : Bank 12 := ⟨j.val-14,by have bound := j.isLt; omega⟩
    have e : rankBank p = j := Fin.ext (by
      change 14+(j.val-14) = j.val
      omega)
    rw [← e,liftStore_at,clauseAndRanks_right]

/-- Read and classify a clause in one group of banks. The already
prepared rank table in the second group is unchanged. -/
def loadRankClause : Block 26 := liftBlock clauseBank classifyClause

theorem loadRankClause_runs {n : Nat} (c : List (Literal n)) (cap : c.length ≤ 3)
    (tail acc : Word) (ranks : Store 12) :
    ∃ t ≤ 17*(DenseInput.clauseRecord c).length+51, ∃ m,
      loadRankClause.Run (clauseAndRanks
        (clauseState (DenseInput.clauseRecord c++tail) acc) ranks) t
        (clauseAndRanks m ranks) ∧
      (tops m 1 == some true) = CNFTrace.tautological c ∧
      ∀ j : Bank 12, j ≠ 1 →
        m j = loadedClause (clauseState (DenseInput.clauseRecord c++tail) acc) c tail j := by
  obtain ⟨t,ht,m,run,check,views⟩ := classifyClause_runs c cap tail acc
  have h := liftRun clauseBank (clauseAndRanks (clauseState (DenseInput.clauseRecord c++tail) acc) ranks) run
  rw [placed_left,placed_left] at h
  exact ⟨t,ht,m,h,check,views⟩

#print axioms loadRankClause_runs

end WidthPaper.ReductionComplete.Normalize

