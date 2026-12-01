import ScheduleCanonicalCase
import ReductionHeaderReject

set_option autoImplicit false

namespace WidthPaper.ReductionComplete.Normalize

open ReadTwo FinalHard.Blocks StackWire

open private WidthPaper.ReductionComplete.Normalize.pushOutput
  WidthPaper.ReductionComplete.Normalize.pushOutput_runs from ScheduleCanonicalCase

def guardedWordBlock (check main : Machine) (fallback : Word) : Block (main.work+check.work+2) :=
  let a := firstBanks main.work check.work
  let b := nextBanks main.work check.work
  (copyForward (a 0) (b 0) (b 1)).seq ((liftBlock b (numericMachineBlock check)).seq
    (Block.test (fun tops => tops (b 1) == some true)
      (liftBlock a (numericMachineBlock main)) (liftBlock a (WidthPaper.ReductionComplete.Normalize.pushOutput fallback))))

/-- On a charged copy of the original word, a Boolean validation stage
selects either the supplied machine on the preserved input or the fixed
fallback word. This combinator does not assume what is being validated. -/
theorem guardedWordBlock_runs (check main : Machine) (fallback w out : Word) (pass : Bool) (u T : Nat)
    (scan : check.Runs (check.initial w) u [pass])
    (runIf : pass = true → ∃ v ≤ T, main.Runs (main.initial w) v out)
    (reject : pass = false → out = fallback) :
    ∃ t ≤ 6*w.length+2+u+(T+2*fallback.length+2),
      (guardedWordBlock check main fallback).machine.Runs
        ((guardedWordBlock check main fallback).machine.initial w) t out := by
  let k := main.work
  let d := check.work
  let a := firstBanks k d
  let b := nextBanks k d
  let p := (main.initial w).stack
  let q := (check.initial w).stack
  let blank : Store d := fun _ => []
  let start := @twoStores k d p blank
  have diff : b 0 ≠ b 1 := fun e => by
    have z := congrArg Fin.val (b.injective e)
    exact Nat.zero_ne_one z
  have P := copyForward_runs (a 0) (b 0) (b 1) (bank_groups_disjoint _ _) (bank_groups_disjoint _ _)
    diff start ((twoStores_right ..).trans rfl)
  have left : start (a 0) = w := (twoStores_left ..).trans rfl
  have right : start (b 0) = [] := (twoStores_right ..).trans rfl
  rw [left,right,List.append_nil] at P
  have state : put blank 0 w = q := by
    funext j
    by_cases h : j = 0
    · subst j
      exact put_here ..
    · have v : j.val ≠ 0 := fun e => h (Fin.ext e)
      change put blank 0 w j = if j.val = 0 then w else []
      rw [put_other _ h,if_neg v]
  have shape : put start (b 0) w = twoStores p q := by
    change put (twoStores p blank) (nextBanks k d 0) w = _
    rw [twoStores_put_next,state]
  rw [shape] at P
  have init := @twoStores_initial k d (numericMachineBlock main) (guardedWordBlock check main fallback) w
  change start = ((guardedWordBlock check main fallback).machine.initial w).stack at init
  rw [init] at P
  obtain ⟨endCheck,B,hB⟩ := numericMachineBlock_exec scan
  have B' : (numericMachineBlock check).Run q u endCheck := B
  let z := twoStores p endCheck
  let test : Tops (k+d+2) → Bool := fun tops => tops (b 1) == some true
  have flag : test (tops z) = pass := by
    change ((z (b 1)).head? == some true) = pass
    rw [show z (b 1) = endCheck 1 from twoStores_right ..,hB]
    cases pass <;> rfl
  let on := liftBlock a (numericMachineBlock main)
  let off := liftBlock a (WidthPaper.ReductionComplete.Normalize.pushOutput fallback)
  have branch : ∃ v ≤ T+2*fallback.length+2, ∃ res, (Block.test test on off).Run z v res ∧ res (a 1) = out := by
    cases pass
    · have tmp := WidthPaper.ReductionComplete.Normalize.pushOutput_runs fallback p
      have good : put p 1 (fallback++p 1) 1 = out := by
        rw [put_here,show p 1 = [] from rfl,List.append_nil,reject rfl]
      exact ⟨_,by omega,_,Block.test_no flag (lift_first_run endCheck tmp),(twoStores_left ..).trans good⟩
    · obtain ⟨v,hv,C⟩ := runIf rfl
      obtain ⟨res,Y,h⟩ := numericMachineBlock_exec C
      have Y' : (numericMachineBlock main).Run p v res := Y
      exact ⟨v+1,by omega,_,Block.test_yes flag (lift_first_run endCheck Y'),(twoStores_left ..).trans h⟩
  obtain ⟨v,hv,res,C,h⟩ := branch
  have all := Block.seq_run P (Block.seq_run (lift_next_run p B') C)
  exact ⟨_,by omega,h ▸ all.physical⟩

#print axioms guardedWordBlock_runs

end WidthPaper.ReductionComplete.Normalize

