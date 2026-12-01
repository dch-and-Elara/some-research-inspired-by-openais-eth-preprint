import SignedClockActualTick

set_option autoImplicit false

namespace WidthPaper.ReductionComplete.Normalize

open FinalHard.Blocks StackWire ReadTwo

/-- Reserve four literal positions between the clock registers and the
per-call workspace for the physically retained matching tape and bounds. -/
def clockEmbedding : Bank 82 ↪ Bank 86 where
  toFun i := ⟨if i.val<14 then i.val else i.val+4,by
    have p := i.isLt
    split <;> omega⟩
  inj' := by
    intro i j h
    apply Fin.ext
    have e := congrArg (fun k : Bank 86 => k.val) h
    change (if i.val<14 then i.val else i.val+4) =
      (if j.val<14 then j.val else j.val+4) at e
    by_cases a : i.val<14 <;> by_cases b : j.val<14 <;> simp only [a,b,if_true,if_false] at e <;> omega

theorem clockEmbedding_first (i : Bank 12) :
    clockEmbedding (firstBanks 12 68 i) = firstBanks 16 68 (firstBanks 12 2 i) := by
  apply Fin.ext
  change (if i.val<14 then i.val else i.val+4) = i.val
  rw [if_pos i.isLt]

theorem clockEmbedding_next (i : Bank 68) :
    clockEmbedding (nextBanks 12 68 i) = nextBanks 16 68 i := by
  apply Fin.ext
  change (if 14+i.val<14 then 14+i.val else 14+i.val+4) = 18+i.val
  rw [if_neg (by omega)]
  omega

private theorem clockEmbedding_store (a : Store 12) (b : Store 2) (c : Store 68) :
    liftStore clockEmbedding (twoStores (twoStores (emptyStore 12) b) (emptyStore 68))
      (twoStores a c) = twoStores (twoStores a b) c := by
  funext j
  by_cases h : j.val<14
  · let i : Bank 12 := ⟨j.val,h⟩
    have e : clockEmbedding (firstBanks 12 68 i) = j := by
      rw [clockEmbedding_first]
      exact Fin.ext rfl
    rw [← e,liftStore_at,twoStores_left,clockEmbedding_first,twoStores_left,twoStores_left]
  · by_cases k : j.val<18
    · have no : location clockEmbedding j = none := by
        cases z : location clockEmbedding j with
        | none => rfl
        | some i =>
          have E := congrArg (fun n : Bank 86 => n.val) (location_some clockEmbedding z)
          change (if i.val<14 then i.val else i.val+4) = j.val at E
          split at E <;> omega
      simp [liftStore,no,twoStores,h,k]
    · let i : Bank 68 := ⟨j.val-18,by have := j.isLt; omega⟩
      have e : clockEmbedding (nextBanks 12 68 i) = j := by
        rw [clockEmbedding_next]
        apply Fin.ext
        change 18+(j.val-18)=j.val
        omega
      rw [← e,liftStore_at,twoStores_right,clockEmbedding_next,twoStores_right]

theorem keepClockInputs {P : Block 82} {a a' : Store 12} {t : Nat} {c c' : Store 68}
    (b : Store 2) (r : P.Run (twoStores a c) t (twoStores a' c')) :
    (liftBlock clockEmbedding P).Run (twoStores (twoStores a b) c) t
      (twoStores (twoStores a' b) c') := by
  have h := liftRun clockEmbedding (twoStores (twoStores (emptyStore 12) b) (emptyStore 68)) r
  rw [clockEmbedding_store,clockEmbedding_store] at h
  exact h

#print axioms keepClockInputs
end WidthPaper.ReductionComplete.Normalize
