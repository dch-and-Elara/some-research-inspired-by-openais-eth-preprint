import ScheduleCrownLog
import ScheduleCrownPadding
import Mathlib.Data.Nat.Log

set_option autoImplicit false

namespace WidthPaper.ReductionComplete.Normalize

open FinalHard.Blocks StackWire ReadTwo

open private WidthPaper.ReductionComplete.Normalize.halfStore
  WidthPaper.ReductionComplete.Normalize.halfWalk
  WidthPaper.ReductionComplete.Normalize.halfWalk_runs from ScheduleCrownLog
open private WidthPaper.ReductionComplete.Normalize.parityWalk
  WidthPaper.ReductionComplete.Normalize.parityWalk_runs from ScheduleCrownPadding

private abbrev arithmeticStore := WidthPaper.ReductionComplete.Normalize.halfStore

private def shiftRegisters := firstBanks 12 0
private def shiftCounter := nextBanks 12 0
private def shiftFuel (n : Nat) : Store 0 := fun j => if j = 0 then marks n else []

private def divideRank : Block 12 :=
  (WidthPaper.ReductionComplete.Normalize.halfWalk).seq (move 2 0)

private theorem divideRank_runs (n : Nat) :
    ∃ t ≤ 11*n+2, divideRank.Run (arithmeticStore n 0 0) t (arithmeticStore (n/2) 0 0) := by
  obtain ⟨u,hu,A⟩ := WidthPaper.ReductionComplete.Normalize.halfWalk_runs n 0 0
  rw [Nat.zero_add] at A
  let s := arithmeticStore 0 (n/2) 0
  have B := move_run (2 : Bank 12) 0 (by decide) s
  have fmt : put (put s 2 []) 0 (marks (n/2)) = arithmeticStore (n/2) 0 0 := by
    funext j
    fin_cases j <;> rfl
  rw [show s 2 = marks (n/2) from rfl,show s 0 = [] from rfl,
    marks_len,marks_rev,List.append_nil,fmt] at B
  exact ⟨_,by omega,Block.seq_run A B⟩

private def shiftStep : Block 14 :=
  (liftBlock shiftRegisters divideRank).seq (changeOne (shiftCounter 0) .pop)

private def shiftWalk : Block 14 := Block.loop (nonempty (shiftCounter 0)) shiftStep

private theorem shiftWalk_runs (n j M : Nat) (fit : n ≤ M) :
    ∃ t ≤ (11*M+5)*j+1,
      shiftWalk.Run (twoStores (arithmeticStore n 0 0) (shiftFuel j)) t
        (twoStores (arithmeticStore (n/2^j) 0 0) (shiftFuel 0)) := by
  induction j generalizing n with
  | zero =>
    have done : nonempty (shiftCounter 0) (tops (twoStores (arithmeticStore n 0 0) (shiftFuel 0))) = false := by
      change (twoStores (arithmeticStore n 0 0) (shiftFuel 0) (shiftCounter 0)).head?.isSome = false
      rw [shiftCounter,twoStores_right]
      rfl
    refine ⟨1,by omega,?_⟩
    rw [pow_zero,Nat.div_one]
    exact Block.loop_done done
  | succ j ih =>
    obtain ⟨u,hu,A⟩ := divideRank_runs n
    let s := arithmeticStore (n/2) 0 0
    let f := shiftFuel (j+1)
    have B := changeOne_run (shiftCounter 0) .pop (twoStores s f)
    have fmt : put f 0 (StackOp.apply .pop (f 0)) = shiftFuel j := by
      funext x
      fin_cases x <;> rfl
    simp only [shiftCounter,twoStores_right,twoStores_put_next,fmt] at B
    obtain ⟨v,hv,C⟩ := ih (n/2) (by omega)
    have Go : nonempty (shiftCounter 0) (tops (twoStores (arithmeticStore n 0 0) f)) = true := by
      change (twoStores (arithmeticStore n 0 0) f (shiftCounter 0)).head?.isSome = true
      rw [shiftCounter,twoStores_right]
      rfl
    have all := Block.loop_step Go (Block.seq_run (lift_first_run f A) B) C
    have eq : n/2/2^j = n/2^(j+1) := by rw [Nat.div_div_eq_div_mul,pow_succ,Nat.mul_comm 2]
    rw [eq] at all
    refine ⟨u+2+v+1,?_,all⟩
    rw [Nat.mul_succ]
    omega

def bitProbeInput (n j : Nat) : Store 14 :=
  twoStores (arithmeticStore n 0 0) (shiftFuel j)

def bitProbeOutput (b : Bool) : Store 14 :=
  twoStores (put (padStore 0 0) 1 (if b then [true] else [])) (shiftFuel 0)

def crownBitProbe : Block 14 :=
  shiftWalk.seq (liftBlock shiftRegisters WidthPaper.ReductionComplete.Normalize.parityWalk)

/-- Read the bit used for a marker/helper split from physical unary
rank and position registers, with no precomputed routing bit. -/
theorem crownBitProbe_runs (n j M : Nat) (fit : n ≤ M) :
    ∃ t ≤ (11*M+5)*j+6*M+2,
      crownBitProbe.Run (bitProbeInput n j) t (bitProbeOutput (n.testBit j)) := by
  obtain ⟨u,hu,A⟩ := shiftWalk_runs n j M fit
  let v := n/2^j
  obtain ⟨w,hw,B⟩ := WidthPaper.ReductionComplete.Normalize.parityWalk_runs v
  have arith : arithmeticStore v 0 0 = padStore v 0 := by
    funext x
    fin_cases x <;> rfl
  change shiftWalk.Run (bitProbeInput n j) u (twoStores (arithmeticStore v 0 0) (shiftFuel 0)) at A
  rw [arith] at A
  have bit : marks (v%2) = if n.testBit j then [true] else [] := by
    rw [Nat.testBit_eq_decide_div_mod_eq]
    change marks (v%2) = if decide (v%2 = 1) then [true] else []
    have cases : v%2 = 0 ∨ v%2 = 1 := by omega
    rcases cases with h | h <;> rw [h] <;> rfl
  rw [bit] at B
  have cap : v ≤ M := (Nat.div_le_self ..).trans fit
  exact ⟨_,by omega,Block.seq_run A (lift_first_run (shiftFuel 0) B)⟩

#print axioms crownBitProbe_runs

end WidthPaper.ReductionComplete.Normalize

