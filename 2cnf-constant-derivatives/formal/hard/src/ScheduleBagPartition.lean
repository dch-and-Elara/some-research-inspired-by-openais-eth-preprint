import ScheduleBagPrefix

set_option autoImplicit false

namespace WidthPaper.ReductionComplete.Normalize

open ReadTwo FinalHard.Blocks StackWire

open private WidthPaper.ReductionComplete.Normalize.budgetStore from ScheduleBagPrefix

private abbrev stackFuel := WidthPaper.ReductionComplete.Normalize.budgetStore
private def rowBanks := firstBanks 12 0
private def flagBanks := nextBanks 12 0

def partitionHitStore (i n : Nat) (before after : Bool) : Store 14 :=
  twoStores (hitStore [] i after)
    (put (stackFuel n) 1 (if before then [true] else []))

/-- Scan both sides of a chosen cut on the same physical input. The
first flag is saved before resetting the check for the suffix. -/
def partitionHitBlock : Block 14 :=
  hitPrefixBlock.seq ((move (rowBanks 8) (flagBanks 1)).seq (liftBlock rowBanks scanHitRows))

theorem partitionHitBlock_runs (F : Emitter.RawCNF) (i cut M : Nat)
    (short : ∀ row ∈ F, row.length ≤ 3)
    (bounded : ∀ row ∈ F, ∀ p ∈ row, p.1 ≤ M) (needle : i ≤ M) :
    ∃ t ≤ (72*M+328)*F.length+6,
      partitionHitBlock.Run (prefixHitStore F i false cut) t
        (partitionHitStore i (cut-F.length) ((F.take cut).any (rowHits i)) ((F.drop cut).any (rowHits i))) := by
  let suffix := F.drop cut
  let left := (F.take cut).any (rowHits i)
  let right := suffix.any (rowHits i)
  let result := hitStore (numericCNFWire suffix) i left
  let f := stackFuel (cut-F.length)
  let g := put f 1 (if left then [true] else [])
  obtain ⟨u,hu,A⟩ := hitPrefixBlock_runs F i cut M false short bounded needle
  rw [Bool.false_or] at A
  have moveFlag := move_run (rowBanks 8) (flagBanks 1) (bank_groups_disjoint _ _).symm (twoStores result f)
  have qFlag : result 8 = if left then [true] else [] := rfl
  have targetEmpty : f 1 = [] := rfl
  simp only [rowBanks,flagBanks,twoStores_left,twoStores_right,twoStores_put_first,twoStores_put_next,
    qFlag,targetEmpty,List.append_nil] at moveFlag
  have flip : (if left then [true] else []).reverse = if left then [true] else [] := by cases left <;> rfl
  rw [flip] at moveFlag
  have clear : put result 8 [] = hitStore (numericCNFWire suffix) i false := by
    funext j
    fin_cases j <;> rfl
  rw [clear] at moveFlag
  obtain ⟨v,hv,B⟩ := scanHitRows_runs suffix i M false (fun r hr => short r (List.mem_of_mem_drop hr))
    (fun r hr => bounded r (List.mem_of_mem_drop hr)) needle
  rw [Bool.false_or] at B
  have run := Block.seq_run A (Block.seq_run moveFlag (lift_first_run g B))
  have flagBound : (if left then [true] else []).length ≤ 1 := by cases left <;> decide
  have firstCap := Nat.mul_le_mul_left (36*M+165) (Nat.min_le_right cut F.length)
  have secondCap := Nat.mul_le_mul_left (36*M+163) (show suffix.length ≤ F.length by dsimp only [suffix]; rw [List.length_drop]; omega)
  have cap : (36*M+165)*F.length+(36*M+163)*F.length = (72*M+328)*F.length := by
    have sum : (36*M+165)+(36*M+163) = 72*M+328 := by omega
    rw [← Nat.add_mul,sum]
  change v ≤ (36*M+163)*suffix.length+1 at hv
  exact ⟨_,by omega,run⟩

#print axioms partitionHitBlock_runs

end WidthPaper.ReductionComplete.Normalize

