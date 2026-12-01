import DenseRetainedRows

set_option autoImplicit false

namespace WidthPaper.ReductionComplete.Normalize

open ReadTwo FinalHard.Blocks StackWire

private abbrev W : Nat := rowsMachine.work+2

private def tableBanks : Bank W ↪ Bank (W+6) :=
  ⟨fun j => ⟨j.val,by have h := j.isLt; omega⟩,fun _ _ h => Fin.ext (congrArg (fun q : Bank (W+6) => q.val) h)⟩

private def recordBanks : Bank 5 ↪ Bank (W+6) :=
  ⟨fun j => ⟨if j.val = 0 then W else W+1+j.val,by
      have h := j.isLt
      split <;> omega⟩,by
    intro i j e
    apply Fin.ext
    have h := congrArg Fin.val e
    change (if i.val = 0 then W else W+1+i.val) =
      (if j.val = 0 then W else W+1+j.val) at h
    split at h <;> split at h <;> omega⟩

private theorem fresh (j : Bank 5) (ne : j ≠ 0) (i : Bank W) :
    tableBanks i ≠ recordBanks j := by
  intro e
  have z := congrArg Fin.val e
  have li := i.isLt
  have jn : j.val ≠ 0 := fun h => ne (Fin.ext h)
  change i.val = (if j.val = 0 then W else W+1+j.val) at z
  rw [if_neg jn] at z
  omega

/-- Present the actual original clause records and the canonical rank
table to a common stack frame. The decoder is replayed on the retained
input while the rank table is parked on bank 1. -/
def rescanWithRows : Block (W+6) :=
  (liftBlock tableBanks retainedRows).seq (liftBlock recordBanks DenseInput.decode)

theorem rescanWithRows_runs (s : SAT3) :
    let L := s.word.length
    ∃ t ≤ 4063*L+94+(sortStepCost L L+1)*L+18*(L*(2*L+1))+(27*L+7)*(3*L),
      ∃ z, rescanWithRows.Run (rescanWithRows.machine.initial s.word).stack t z ∧
        z 1 = DenseTable.rowWire (DenseRank.sparseKeys s) 0 ∧
        z (recordBanks 1) = DenseInput.records s.clauses := by
  dsimp only
  let empty : Store (W+6) := fun _ => []
  obtain ⟨t,ht,y,first,table,raw⟩ := retainedRows_runs s
  let mid := liftStore tableBanks empty y
  have run₁ := liftRun tableBanks empty first
  have init : liftStore tableBanks empty (retainedRows.machine.initial s.word).stack =
      (rescanWithRows.machine.initial s.word).stack := by
    funext j
    cases h : location tableBanks j with
    | none =>
      have ne : j ≠ 0 := by
        intro q
        have v : tableBanks 0 = j := q.symm
        rw [← v,location_image] at h
        contradiction
      simp [liftStore,h,empty,Machine.initial,ne]
    | some i =>
      have e := location_some tableBanks h
      rw [← e,liftStore_at]
      rfl
  rw [init] at run₁
  obtain ⟨u,hu,p⟩ := DenseInput.encoded_runs s
  have p' : DenseInput.decode.machine.Runs (DenseInput.decode.machine.initial s.word) u
      (DenseInput.records s.clauses) := by
    cases p
    assumption
  obtain ⟨z,run₂,result,untouched⟩ := primitive_on_banks recordBanks mid p'
  have init₂ : liftStore recordBanks mid (DenseInput.decode.machine.initial s.word).stack = mid := by
    funext j
    cases h : location recordBanks j with
    | none => simp [liftStore,h]
    | some i =>
      have e := location_some recordBanks h
      rw [← e,liftStore_at]
      by_cases q : i = 0
      · subst i
        have eq : recordBanks 0 = tableBanks (savedBank rowsMachine) := rfl
        change s.word = liftStore tableBanks empty y (recordBanks 0)
        rw [eq,liftStore_at,raw]
      · have hv : i.val ≠ 0 := fun he => q (Fin.ext he)
        have loc : location tableBanks (recordBanks i) = none := by
          cases ll : location tableBanks (recordBanks i) with
          | none => rfl
          | some j => exact False.elim (fresh i q j (location_some tableBanks ll))
        change (if i.val = 0 then s.word else []) = liftStore tableBanks empty y (recordBanks i)
        rw [if_neg hv]
        simp [liftStore,loc,empty]
  rw [init₂] at run₂
  have untouched₁ : ∀ i, recordBanks i ≠ (1 : Bank (W+6)) := by
    intro i e
    have eq := congrArg Fin.val e
    change (if i.val = 0 then W else W+1+i.val) = 1 at eq
    have size : 2 ≤ W := by change 2 ≤ rowsMachine.work+2; omega
    split at eq <;> omega
  refine ⟨t+u,by omega,z,Block.seq_run run₁ run₂,?_,result⟩
  rw [untouched 1 untouched₁]
  exact (liftStore_at tableBanks empty y 1).trans table

#print axioms rescanWithRows_runs

end WidthPaper.ReductionComplete.Normalize

