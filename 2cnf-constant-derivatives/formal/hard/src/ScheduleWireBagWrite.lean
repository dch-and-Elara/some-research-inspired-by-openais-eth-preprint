import ScheduleWireBagDecision
import ScheduleBagTriple

set_option autoImplicit false

namespace WidthPaper.ReductionComplete.Normalize

open FinalHard.Blocks StackWire ReadTwo

private def testBanks := firstBanks 44 12
private def outputBanks := nextBanks 44 12
private def controlBank (j : Bank 12) : Bank 44 := firstBanks 12 30 j
private def verdictBank : Bank 44 := nextBanks 12 30 (nextBanks 14 14 (firstBanks 12 0 5))

private def selectWire (w : Tops 58) : Bool :=
  w (testBanks verdictBank) == some true

private def copySelectedRank : Block 58 :=
  copyForward (testBanks (controlBank 4)) (outputBanks 3) (outputBanks 9)

private def writeSelectedWire : Block 58 :=
  copySelectedRank.seq (liftBlock outputBanks emitBagTriangle)

def writeWireBagBlock : Block 58 :=
  (liftBlock testBanks wireBagDecision).seq
    (Block.test selectWire writeSelectedWire Block.skip)

/-- Scan the original truth rows for a wire's actual interval, and write
its three vertex fields to the bag only if the event is in the interval.
The size counter is updated by the same running block. -/
theorem writeWireBagBlock_runs (F : Emitter.RawCNF) (i t M n : Nat) (out : Word)
    (short : ∀ row ∈ F, row.length ≤ 3)
    (bounded : ∀ row ∈ F, ∀ p ∈ row, p.1 ≤ M) (needle : i ≤ M) :
    let b := wireBagTest F i t
    ∃ u ≤ 6*(numericCNFWire F).length+111*i+10*t+2*((72*M+328)*F.length+6)+115,
      writeWireBagBlock.Run (twoStores (wireBagInput F i t) (triangleBagFieldStore 0 n out)) u
        (twoStores (wireBagResult F i t) (triangleBagFieldStore 0 (n+if b then 3 else 0)
          (if b then (vertexRecords [3*i,3*i+1,3*i+2]).reverse++out else out))) := by
  dsimp only
  let b := wireBagTest F i t
  let s := wireBagResult F i t
  let q := triangleBagFieldStore 0 n out
  obtain ⟨u,hu,A⟩ := wireBagDecision_runs F i t M short bounded needle
  have read : selectWire (tops (twoStores s q)) = b := by
    change ((twoStores s q (testBanks verdictBank)).head? == some true) = b
    rw [testBanks,twoStores_left]
    have h : s verdictBank = [b] := by
      dsimp only [s,wireBagResult,verdictBank]
      rw [twoStores_right,twoStores_right,put_here]
    rw [h]
    cases b <;> rfl
  have rank : s (controlBank 4) = marks i := by
    dsimp only [s,wireBagResult,controlBank]
    rw [twoStores_left,put_other _ (by decide : (4 : Bank 12) ≠ 12)]
    rfl
  have diff : outputBanks 3 ≠ outputBanks 9 :=
    fun e => (by decide : (3 : Bank 12) ≠ 9) (outputBanks.injective e)
  have C := copyForward_runs (testBanks (controlBank 4)) (outputBanks 3) (outputBanks 9)
    (bank_groups_disjoint _ _) (bank_groups_disjoint _ _) diff (twoStores s q)
    ((twoStores_right s q 9).trans rfl)
  simp only [testBanks,outputBanks,twoStores_left,twoStores_right,twoStores_put_next,
    rank,show q 3 = [] from rfl,List.append_nil,marks_len] at C
  have fmt : put q 3 (marks i) = triangleBagFieldStore i n out := by
    funext j
    fin_cases j <;> rfl
  rw [fmt] at C
  have R := lift_next_run s (emitBagTriangle_runs i n out)
  have last : writeSelectedWire.Run (twoStores s q) ((6*i+2)+(93*i+64)) _ :=
    Block.seq_run C R
  cases h : b <;> rw [h] at read
  · have finish := Block.test_no (yes := writeSelectedWire) read (Block.skip_run (twoStores s q))
    have eq : wireBagTest F i t = false := h
    rw [eq]
    exact ⟨u+2,by omega,Block.seq_run (lift_first_run q A) finish⟩
  · have finish := Block.test_yes (no := Block.skip) read last
    have eq : wireBagTest F i t = true := h
    rw [eq]
    exact ⟨u+((6*i+2)+(93*i+64)+1),by omega,Block.seq_run (lift_first_run q A) finish⟩

#print axioms writeWireBagBlock_runs

end WidthPaper.ReductionComplete.Normalize

