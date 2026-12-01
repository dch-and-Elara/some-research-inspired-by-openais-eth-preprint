import ScheduleBagRow

set_option autoImplicit false

namespace WidthPaper.ReductionComplete.Normalize

open ReadTwo FinalHard.Blocks StackWire

private def bagScanLeft := firstBanks 12 0
private def bagScanRight := nextBanks 12 0

private def budgetStore (n : Nat) : Store 0 := fun j => if j = 0 then marks n else []

def prefixHitStore (F : Emitter.RawCNF) (i : Nat) (seen : Bool) (n : Nat) : Store 14 :=
  twoStores (hitStore (numericCNFWire F) i seen) (budgetStore n)

private def hitPrefixRunning (v : Tops 14) : Bool :=
  nonempty (bagScanLeft 0) v && nonempty (bagScanRight 0) v

private def hitPrefixStep : Block 14 :=
  (liftBlock bagScanLeft scanHitRow).seq (changeOne (bagScanRight 0) .pop)

def hitPrefixBlock : Block 14 := Block.loop hitPrefixRunning hitPrefixStep

private theorem hitPrefixEnabled (F : Emitter.RawCNF) (i : Nat) (seen : Bool) (n : Nat) :
    hitPrefixRunning (tops (prefixHitStore F i seen n)) =
      (!F.isEmpty && (n != 0)) := by
  unfold hitPrefixRunning nonempty tops prefixHitStore
  rw [bagScanLeft,bagScanRight,twoStores_left,twoStores_right]
  cases F <;> cases n <;> rfl

/-- Scan at most n row records and stop at the next row boundary. The
remaining rows and unused fuel are kept in the machine. -/
theorem hitPrefixBlock_runs (F : Emitter.RawCNF) (i n M : Nat) (seen : Bool)
    (short : ∀ row ∈ F, row.length ≤ 3)
    (bounded : ∀ row ∈ F, ∀ p ∈ row, p.1 ≤ M) (needle : i ≤ M) :
    ∃ t ≤ (36*M+165)*min n F.length+1,
      hitPrefixBlock.Run (prefixHitStore F i seen n) t
        (prefixHitStore (F.drop n) i (seen || (F.take n).any (rowHits i)) (n-F.length)) := by
  induction F generalizing seen n with
  | nil =>
    have h : hitPrefixRunning (tops (prefixHitStore [] i seen n)) = false := by rw [hitPrefixEnabled]; rfl
    simpa only [List.length_nil,List.drop_nil,List.take_nil,Nat.min_zero,Nat.mul_zero,Nat.zero_add,
      List.any_nil,Bool.or_false,Nat.sub_zero] using
      (show ∃ t ≤ 1, hitPrefixBlock.Run (prefixHitStore [] i seen n) t (prefixHitStore [] i seen n)
        from ⟨1,le_rfl,Block.loop_done h⟩)
  | cons row F ih =>
    cases n with
    | zero =>
      have h : hitPrefixRunning (tops (prefixHitStore (row::F) i seen 0)) = false := by
        rw [hitPrefixEnabled]
        rfl
      simpa only [List.drop_zero,List.take_zero,Nat.zero_min,Nat.mul_zero,Nat.zero_add,
        List.any_nil,Bool.or_false,Nat.zero_sub] using
        (show ∃ t ≤ 1, hitPrefixBlock.Run (prefixHitStore (row::F) i seen 0) t (prefixHitStore (row::F) i seen 0)
          from ⟨1,le_rfl,Block.loop_done h⟩)
    | succ n =>
      obtain ⟨a,ha,scan⟩ := scanHitRow_runs row (numericCNFWire F) i M seen
        (short _ List.mem_cons_self) (bounded _ List.mem_cons_self) needle
      let s := hitStore (numericCNFWire F) i (seen || rowHits i row)
      let fuel := budgetStore (n+1)
      have A := lift_first_run fuel scan
      have B := changeOne_run (bagScanRight 0) .pop (twoStores s fuel)
      have fmt : put fuel 0 (StackOp.apply .pop (fuel 0)) = budgetStore n := by
        funext j
        fin_cases j <;> rfl
      simp only [bagScanRight,twoStores_right,twoStores_put_next,fmt] at B
      have next : hitPrefixStep.Run (prefixHitStore (row::F) i seen (n+1)) (a+2)
          (prefixHitStore F i (seen || rowHits i row) n) := Block.seq_run A B
      obtain ⟨b,hb,rest⟩ := ih n (seen || rowHits i row)
        (fun r hr => short r (List.mem_cons_of_mem _ hr))
        (fun r hr => bounded r (List.mem_cons_of_mem _ hr))
      have yes : hitPrefixRunning (tops (prefixHitStore (row::F) i seen (n+1))) = true := by
        rw [hitPrefixEnabled]
        rfl
      have all := Block.loop_step yes next rest
      have rate : min (n+1) (row::F).length = min n F.length+1 := by
        rw [List.length_cons]
        omega
      refine ⟨a+2+b+1,?_,?_⟩
      · rw [rate,Nat.mul_succ]
        omega
      · simpa only [hitPrefixBlock,List.drop_succ_cons,List.take_succ_cons,List.any_cons,
          List.length_cons,Nat.succ_sub_succ_eq_sub,Bool.or_assoc] using all

#print axioms hitPrefixBlock_runs

end WidthPaper.ReductionComplete.Normalize

