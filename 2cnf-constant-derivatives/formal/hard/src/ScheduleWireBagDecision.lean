import ScheduleBagMembership
import ScheduleUnaryEqual
import StackArithmetic

set_option autoImplicit false

namespace WidthPaper.ReductionComplete.Normalize

open FinalHard.Blocks StackWire ReadTwo

def wireBagOrdinals (t i n : Nat) : Store 12 :=
  fun j => if j = 3 then marks t else if j = 4 then marks i else if j = 5 then marks n else []

private def fallbackAt := firstBanks 12 30
private def scansAt := nextBanks 12 30

private def addFallback : Block 12 :=
  (copyAdd 4 5 9).seq (unaryEqualAt 3 5 (by decide) (by decide) (by decide))

private theorem addFallback_runs (t i n : Nat) :
    ∃ c ≤ 4*min t (n+i)+6*i+36,
      addFallback.Run (wireBagOrdinals t i n) c
        (put (wireBagOrdinals t i (n+i)) 12 [decide (t = n+i)]) := by
  let s := wireBagOrdinals t i n
  have A := copyAdd_run (a := (4 : Bank 12)) (b := 5) (tmp := 9)
    (by decide) (by decide) (by decide) s i rfl rfl
  have fmt : put s 5 (marks i++s 5) = wireBagOrdinals t i (n+i) := by
    rw [show s 5 = marks n from rfl,marks_concat,Nat.add_comm i n]
    funext j
    fin_cases j <;> rfl
  rw [fmt] at A
  let q := wireBagOrdinals t i (n+i)
  obtain ⟨v,hv,B⟩ := unaryEqualAt_runs 3 5 (by decide) (by decide) (by decide) q t (n+i)
    rfl rfl rfl rfl
  have run := Block.seq_run A B
  exact ⟨_,by omega,run⟩

def wireBagInput (F : Emitter.RawCNF) (i t : Nat) : Store 44 :=
  twoStores (wireBagOrdinals t i F.length)
    (twoStores (prefixHitStore F i false t) (fun _ : Bank 14 => []))

private def chooseFallback (w : Tops 44) : Bool := w (fallbackAt 12) == some true

def wireBagDecision : Block 44 :=
  (liftBlock fallbackAt addFallback).seq
    (Block.test chooseFallback (liftBlock scansAt (bagProbeBlock true))
      (liftBlock scansAt (bagProbeBlock false)))

def wireBagResult (F : Emitter.RawCNF) (i t : Nat) : Store 44 :=
  let hits (R : Emitter.RawCNF) := R.any (rowHits i)
  let a := partitionHitStore i (t-F.length) (hits (F.take t)) (hits (F.drop t))
  let b := partitionHitStore i (t+1-F.length) (hits (F.take (t+1))) (hits (F.drop (t+1)))
  let verdict : Bank 14 := firstBanks 12 0 5
  twoStores (put (wireBagOrdinals t i (F.length+i)) 12 [decide (t = F.length+i)])
    (twoStores a (put b verdict [wireBagTest F i t]))

/-- Decide membership of a wire triangle from the physical row input
and unary cursor registers. The fallback event is calculated on-stack
from the actual row count and wire rank. -/
theorem wireBagDecision_runs (F : Emitter.RawCNF) (i t M : Nat)
    (short : ∀ row ∈ F, row.length ≤ 3)
    (bounded : ∀ row ∈ F, ∀ p ∈ row, p.1 ≤ M) (needle : i ≤ M) :
    ∃ u ≤ 6*(numericCNFWire F).length+12*i+10*t+2*((72*M+328)*F.length+6)+48,
      wireBagDecision.Run (wireBagInput F i t) u (wireBagResult F i t) := by
  let fallback := decide (t = F.length+i)
  let orig := twoStores (prefixHitStore F i false t) (fun _ : Bank 14 => [])
  let control := put (wireBagOrdinals t i (F.length+i)) 12 [fallback]
  obtain ⟨u,hu,A⟩ := addFallback_runs t i F.length
  obtain ⟨v,hv,B⟩ := bagProbeFromCut_runs F i t M fallback short bounded needle
  have read : chooseFallback (tops (twoStores control orig)) = fallback := by
    change ((twoStores control orig (fallbackAt 12)).head? == some true) = fallback
    rw [fallbackAt,twoStores_left,show control 12 = [fallback] from put_here ..]
    cases fallback <;> rfl
  have val : (((F.take (t+1)).any (rowHits i) && (F.drop t).any (rowHits i)) ||
      (!(F.any (rowHits i)) && fallback)) = wireBagTest F i t := by
    unfold wireBagTest rowHits fallback
    rw [show decide (t = F.length+i) = (t == F.length+i) from
      by by_cases h : t = F.length+i <;> simp [h]]
  rw [val] at B
  have tail := lift_next_run control B
  have tail' : (liftBlock scansAt (bagProbeBlock fallback)).Run (twoStores control orig) v (wireBagResult F i t) :=
    tail
  have branch : (Block.test chooseFallback (liftBlock scansAt (bagProbeBlock true))
      (liftBlock scansAt (bagProbeBlock false))).Run (twoStores control orig) (v+1) (wireBagResult F i t) := by
    cases h : fallback <;> rw [h] at read tail'
    · exact Block.test_no read tail'
    · exact Block.test_yes read tail'
  have m := Nat.min_le_left t (F.length+i)
  exact ⟨_,by omega,Block.seq_run (lift_first_run orig A) branch⟩

#print axioms wireBagDecision_runs

end WidthPaper.ReductionComplete.Normalize

