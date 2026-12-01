import AddressSeedAndTable
import AddressCompleteFromSource

set_option autoImplicit false

namespace WidthPaper.ReductionComplete.Normalize

open ReadTwo FinalHard.Blocks StackWire

private def extendAfter {k : Nat} (prior : Block k) (row : Bank k) : Block (k+28) :=
  let l := firstBanks k 26
  let r := nextBanks k 26
  (liftBlock l prior).seq
    ((move (l row) (r 7)).seq
      ((move (r 7) (r 0)).seq (liftBlock r completeAddressRows)))

private theorem extendAfter_runs {k : Nat} {prior : Block k} (row : Bank k)
    {raw w : Word} {a : Nat} {p : Store k}
    (start : prior.Run (prior.machine.initial raw).stack a p) (output : p row = w)
    {b : Nat} {q : Store 26}
    (finish : completeAddressRows.Run (completeAddressRows.machine.initial w).stack b q) :
    (extendAfter prior row).Run ((extendAfter prior row).machine.initial raw).stack
      (a+(3*w.length+1+(3*w.length+1+b))) (twoStores (put p row []) q) := by
  let l := firstBanks k 26
  let r := nextBanks k 26
  let empty : Store 26 := fun _ => []
  let rear := put empty 7 w.reverse
  let left := put p row []
  have lifted := lift_first_run empty start
  have init : twoStores (prior.machine.initial raw).stack empty =
      ((extendAfter prior row).machine.initial raw).stack :=
    twoStores_initial prior (extendAfter prior row) raw
  rw [init] at lifted
  have x := move_run (l row) (r 7) (bank_groups_disjoint _ _).symm (twoStores p empty)
  dsimp only [l,r] at x
  simp only [twoStores_left,twoStores_right,twoStores_put_first,twoStores_put_next,
    output,show empty 7 = [] from rfl,List.append_nil] at x
  have apart : r 0 ≠ r 7 := fun eq => (by decide : (0 : Bank 26) ≠ 7) (r.injective eq)
  have y := move_run (r 7) (r 0) apart (twoStores left rear)
  dsimp only [r] at y
  simp only [twoStores_right,twoStores_put_next,show rear 7 = w.reverse from rfl,
    show rear 0 = [] from rfl,List.length_reverse,List.reverse_reverse,List.append_nil] at y
  have input : put (put rear 7 []) 0 w = (completeAddressRows.machine.initial w).stack := by
    funext j
    fin_cases j <;> rfl
  rw [input] at y
  exact Block.seq_run lifted (Block.seq_run x (Block.seq_run y (lift_next_run left finish)))

private abbrev SourceBanks (zero : Bool) := (gateSeedFromSource zero).work+addressRowsMachine.work+2
private abbrev rowBank (zero : Bool) := nextBanks (gateSeedFromSource zero).work addressRowsMachine.work 1

/-- The original SAT word supplies the numbered seed, padded address
table and width in one primitive execution. The seed is parked while
the already emitted table is extended. -/
def addressFrontier (zero : Bool) : Block (SourceBanks zero+28) :=
  extendAfter (addressSeedSetup zero) (rowBank zero)

def addressFrontierCost (L : Nat) : Nat :=
  let T := addressRowsCost L
  addressSeedCost L+6*T+2+padAddressCost T

set_option maxHeartbeats 1000000 in
theorem addressFrontier_runs (s : SAT3) (zero : Bool) :
    ∃ t ≤ addressFrontierCost s.word.length, ∃ seed rest tab,
      (addressFrontier zero).Run ((addressFrontier zero).machine.initial s.word).stack t
        (twoStores (twoStores seed rest) tab) ∧
        seed 1 = marks (CanonicalTrace.source s).n++false::seedWire zero ∧
        tab 1 = paddedAddressWord s ∧
        tab completedWidthBank = marks (CNFTrace.addressWidth (CanonicalTrace.source s)) := by
  let w := canonicalAddressWord s
  obtain ⟨a,ha,seed,rows,src,seedOK,rowsOK⟩ := addressSeedSetup_runs s zero
  have r : twoStores seed rows (rowBank zero) = w := (twoStores_right seed rows 1).trans rowsOK
  have coded : taggedRows (sourceAddressKeys s) = w := by
    simp only [taggedRows,sourceAddressKeys,w,canonicalAddressWord,codedRowsWord,List.flatMap_map]
  obtain ⟨b,hb,tab,finish,tabOK,width⟩ := completeAddressRows_frame_runs (sourceAddressKeys s)
  rw [coded] at hb finish
  have wlen : w.length ≤ addressRowsCost s.word.length := by
    obtain ⟨u,hu,p⟩ := addressRowsMachine_runs s
    obtain ⟨st,q,eq⟩ := primitive_frame p
    have h := grow_on_bank q 1
    change (st 1).length ≤ ((addressRowsMachine.initial s.word).stack 1).length+u at h
    rw [eq,show (addressRowsMachine.initial s.word).stack 1 = [] from rfl,List.length_nil,Nat.zero_add] at h
    exact h.trans hu
  have wc : padAddressCost w.length ≤ padAddressCost (addressRowsCost s.word.length) := by
    unfold padAddressCost
    gcongr
  have exactWidth : Nat.clog 2 (sourceAddressKeys s).length = CNFTrace.addressWidth (CanonicalTrace.source s) := by
    simp only [sourceAddressKeys,emitterRows,List.length_map,CNFTrace.addressWidth]
  rw [exactWidth] at width
  have all := extendAfter_runs (rowBank zero) src r finish
  rw [twoStores_put_next] at all
  exact ⟨a+(3*w.length+1+(3*w.length+1+b)),by dsimp only [addressFrontierCost]; omega,
    seed,put rows 1 [],tab,all,seedOK,tabOK,width⟩

#print axioms addressFrontier_runs

end WidthPaper.ReductionComplete.Normalize

