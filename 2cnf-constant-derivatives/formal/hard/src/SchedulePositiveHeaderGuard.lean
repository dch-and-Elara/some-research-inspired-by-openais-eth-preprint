import ScheduleCanonicalPositive
import ScheduleGuardedWord
import ReductionTotalShape

set_option autoImplicit false

namespace WidthPaper.ReductionComplete.Normalize

open ReadTwo FinalHard.Blocks StackWire Emitter

def positiveHeaderGuardMachine (z : Bool) : Machine :=
  (guardedWordBlock FrameLoad.headerStatusBlock.machine (canonicalPositiveMachine z)
    (fallbackInstance z false 0).word).machine

def positiveHeaderGuardBudget (L : Nat) (z : Bool) : Nat :=
  6*L+2+(16*L+55)+(canonicalPositiveBudget L z+2*(fallbackInstance z false 0).word.length+2)

theorem positiveHeaderGuardBudget_poly (z : Bool) : StepPolynomial (fun L => positiveHeaderGuardBudget L z) := by
  let c := StepPolynomial.constant
  let I := StepPolynomial.identity
  exact ((((c 6).mul I).add (c 2)).add (((c 16).mul I).add (c 55))).add
    (((canonicalPositiveBudget_poly z).add (c (2*(fallbackInstance z false 0).word.length))).add (c 2))

private theorem headerMachine_run (w : Word) :
    ∃ t ≤ 16*w.length+55,
      FrameLoad.headerStatusBlock.machine.Runs (FrameLoad.headerStatusBlock.machine.initial w) t
        [(FrameLoad.readHeaders w).isSome] := by
  obtain ⟨t,ht,H⟩ := FrameLoad.headerStatus_runs w
  cases H with
  | primitive H => exact ⟨t,ht,H⟩

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 4096 in
/-- The same positive machine handles canonical words and malformed
headers. Full body validation is a separate obligation. -/
theorem positiveHeaderGuard_runs (w : Word) (z : Bool)
    (scope : (∃ s : SAT3, s.word = w) ∨ FrameLoad.readHeaders w = none) :
    ∃ t ≤ positiveHeaderGuardBudget w.length z,
      (positiveHeaderGuardMachine z).Runs ((positiveHeaderGuardMachine z).initial w) t
        (totalInstance w z false 0).word := by
  obtain ⟨u,hu,H⟩ := headerMachine_run w
  rcases scope with ⟨s,rfl⟩|bad
  · obtain ⟨x,hx,_,_,_,_,_,v,hv,V⟩ := canonicalPositiveMachine_runs s z
    have value : totalInstance s.word z false 0 = x := by
      simp [totalInstance,canonicalInstance,readCanonical_encoded,SignedWord.compile,hx]
    have header : (FrameLoad.readHeaders s.word).isSome = true := by rw [FrameLoad.readHeaders_encoded]; rfl
    rw [header] at H
    have on : true = true → ∃ t ≤ canonicalPositiveBudget s.word.length z,
        (canonicalPositiveMachine z).Runs ((canonicalPositiveMachine z).initial s.word) t x.word := fun _ => ⟨v,hv,V⟩
    have off : true = false → x.word = (fallbackInstance z false 0).word := by intro h; contradiction
    obtain ⟨t,ht,R⟩ := guardedWordBlock_runs FrameLoad.headerStatusBlock.machine (canonicalPositiveMachine z)
      (fallbackInstance z false 0).word s.word x.word true u (canonicalPositiveBudget s.word.length z) H on off
    change (positiveHeaderGuardMachine z).Runs ((positiveHeaderGuardMachine z).initial s.word) t x.word at R
    rw [value]
    exact ⟨t,ht.trans (by unfold positiveHeaderGuardBudget; omega),R⟩
  · have badInstance := (FrameLoad.bad_headers_promised_no w bad z false 0).1
    rw [bad] at H
    obtain ⟨t,ht,R⟩ := guardedWordBlock_runs FrameLoad.headerStatusBlock.machine (canonicalPositiveMachine z)
      (fallbackInstance z false 0).word w (fallbackInstance z false 0).word false u
      (canonicalPositiveBudget w.length z) H (by intro h; contradiction) (fun _ => rfl)
    change (positiveHeaderGuardMachine z).Runs ((positiveHeaderGuardMachine z).initial w) t
      (fallbackInstance z false 0).word at R
    rw [badInstance]
    exact ⟨t,ht.trans (by unfold positiveHeaderGuardBudget; omega),R⟩

#print axioms positiveHeaderGuardBudget_poly
#print axioms positiveHeaderGuard_runs

set_option maxHeartbeats 900000 in
/-- All conclusions of the positive interface hold on the input class
handled by the physical header guard and canonical case dispatcher. -/
theorem scopedPositiveReduction (z : Bool) :
    ∃ degree : Nat, ∀ w : Word,
      ((∃ s : SAT3, s.word = w) ∨ FrameLoad.readHeaders w = none) →
      let x := totalInstance w z false 0
      (∃ t ≤ (w.length+2)^degree, (Program.primitive (positiveHeaderGuardMachine z)).Runs w t x.word) ∧
      x.ValidPath ∧ x.Positive ∧ x.UnitFree ∧
      x.width ≤ 251*Nat.log 2 (w.length+2) ∧
      (x.yes (if z then 0 else 1) ↔ SAT3Language w) := by
  obtain ⟨C,e,cap⟩ := positiveHeaderGuardBudget_poly z
  have two (n : Nat) : n ≤ 2^n := by
    induction n with
    | zero => exact Nat.zero_le _
    | succ n ih =>
      rw [Nat.pow_succ]
      have pos : 0 < 2^n := Nat.pow_pos (by decide)
      omega
  refine ⟨C+e,?_⟩
  intro w scope
  obtain ⟨u,hu,A⟩ := positiveHeaderGuard_runs w z scope
  have factor : C ≤ (w.length+2)^C := (two C).trans (Nat.pow_le_pow_left (by omega) C)
  have exponent : (w.length+1)^e ≤ (w.length+2)^e := Nat.pow_le_pow_left (by omega) e
  have t : u ≤ (w.length+2)^(C+e) := by
    exact (hu.trans ((cap w.length).trans (Nat.mul_le_mul factor exponent))).trans_eq (Nat.pow_add ..).symm
  obtain ⟨path,unit,pos,width⟩ := totalInstance_positive w z 0
  exact ⟨⟨u,t,.primitive A⟩,path,pos,unit,width,totalInstance_semantics w z false 0⟩

#print axioms scopedPositiveReduction

end WidthPaper.ReductionComplete.Normalize

