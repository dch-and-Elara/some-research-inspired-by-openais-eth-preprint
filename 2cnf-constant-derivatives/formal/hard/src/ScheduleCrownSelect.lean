import ScheduleCrownBit
import SchedulePullBank

set_option autoImplicit false

namespace WidthPaper.ReductionComplete.Normalize

open FinalHard.Blocks StackWire ReadTwo

def crownSelectorFlag : Bank 14 := firstBanks 12 0 1

private def crownSelectorScratch : Bank 14 := firstBanks 12 0 9

def crownBitAfter {d : Nat} (rank bit : Bank d) : Block (d+16) :=
  (pullBank rank (firstBanks 12 0 0) crownSelectorScratch).seq
    ((pullBank bit (nextBanks 12 0 0) crownSelectorScratch).seq
      (liftBlock (nextBanks d 14) crownBitProbe))

theorem crownBitAfter_runs {d : Nat} (rank bit : Bank d) (s : Store d)
    (i j M : Nat) (index : s rank = marks i) (place : s bit = marks j) (fit : i ≤ M) :
    ∃ t ≤ (11*M+11)*j+12*M+6,
      (crownBitAfter rank bit).Run (twoStores s (fun _ : Bank 14 => [])) t
        (twoStores s (bitProbeOutput (i.testBit j))) := by
  let z : Store 14 := fun _ => []
  let a := firstBanks 12 0 0
  let b := nextBanks 12 0 0
  let mid := put z a (marks i)
  have A := pullBank_runs rank a crownSelectorScratch (by decide) s z rfl
  have B := pullBank_runs bit b crownSelectorScratch (by decide) s mid rfl
  simp only [index,place,marks_len,show z a = [] from rfl,show mid b = [] from rfl,List.append_nil] at A B
  have loaded : put mid b (marks j) = bitProbeInput i j := by
    funext k
    fin_cases k <;> rfl
  rw [loaded] at B
  obtain ⟨u,hu,C⟩ := crownBitProbe_runs i j M fit
  refine ⟨_,?_,Block.seq_run A (Block.seq_run B (lift_next_run s C))⟩
  rw [show (11*M+11)*j = (11*M+5)*j+6*j by rw [← Nat.add_mul]]
  omega

theorem crownSelectorFlag_exact (b : Bool) :
    bitProbeOutput b crownSelectorFlag = if b then [true] else [] := by
  cases b <;> rfl

theorem clearCrownSelector_runs (b : Bool) :
    (clear crownSelectorFlag).Run (bitProbeOutput b)
      (3*(bitProbeOutput b crownSelectorFlag).length+1) (fun _ => []) := by
  have h : put (bitProbeOutput b) crownSelectorFlag [] = fun _ => [] := by
    funext k
    cases b <;> fin_cases k <;> rfl
  rw [← h]
  exact clear_run crownSelectorFlag (bitProbeOutput b)

#print axioms crownBitAfter_runs
#print axioms crownSelectorFlag_exact
#print axioms clearCrownSelector_runs

end WidthPaper.ReductionComplete.Normalize
