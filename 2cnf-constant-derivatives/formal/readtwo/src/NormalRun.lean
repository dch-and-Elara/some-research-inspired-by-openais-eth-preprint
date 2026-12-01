import SweepClock
import NormalClockBound
import PackWire

namespace WidthPaper.ReadTwo.Complete.PhysicalScheduler
open StackBlocks
open BodyMachine (signedStream)
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 5000000

theorem normal_run (target : Bool) (x : Raw2CNF) (two : x.ReadTwo)
    (normal : (!target && decide (x.used.card < x.n ∧ 0 < x.budget)) = false) :
    ∃ t ≤ normalFactor*(x.word.length+2)^3, (front target).Runs x.word t (rawWire target x.word) := by
  let cs := sourceClauses x
  let n := StackHeader.payload x.n
  let k := StackHeader.payload x.budget
  let L := x.word.length
  let count := 3*cs.length+1
  let es := (compileNumeric cs).map eventNumber
  obtain ⟨a,ha,g,parse,res⟩ := parser_call x.word
  rw [readNumbers_encoded] at res
  obtain ⟨cnt,rfl⟩ := res
  change Exec _ _ a (ready n k cnt cs) at parse
  have kt : ∀ v, (keysOf cs).count v ≤ 2 := by
    simpa only [cs,sourceClauses,keysOf_records] using (StackRawKeys.readTwo_iff x).mp two
  obtain ⟨u,hu,check⟩ := checked_records n k cnt cs kt
  obtain ⟨v,hv,rem,choose⟩ := check_eligibility n k cnt cs (used_fits x)
  let r := beforeChoice n k cnt cs rem
  let base := StackBlocks.set r other []
  let e := 3*(r other).length+1
  let m := L+a+u+v+e
  have enter : Bounded (fun j : R => if j.val = 0 then x.word else []) L := by
    intro j
    by_cases z : j.val = 0 <;> simp [z,L]
  have bd := exec_height choose (exec_height check (exec_height parse enter))
  have clear : Exec (erase other) r e base := erase_spec r other
  have loopStart : sweepBank base .idle cs [] [] = base := by
    funext j
    fin_cases j <;> rfl
  obtain ⟨h,hh,sweep⟩ := schedule_source x base m (exec_height clear bd)
  change Exec scheduleAll (sweepBank base .idle cs [] []) h (sweepBank base .idle [] [] (eventWord es).reverse) at sweep
  rw [loopStart] at sweep
  let endBank := sweepBank base .idle [] [] (eventWord es).reverse
  obtain ⟨s,finish,outputWord⟩ := finish_wire endBank k es rfl rfl rfl
  have wire : rawWire target x.word = Budget.input k es := by
    have tw := (numReadTwo_spec x).mpr two
    simp only [rawWire,readNumbers_encoded,tw,if_true,lastCount_used,payload_value,normal,Bool.false_eq_true,if_false]
    rfl
  have no : shortcut target (tops r) = false := by
    simpa only [r,shortcut_exact,cs,sourceClauses,n,k,lastCount_used,payload_value] using normal
  let constant := constantWire (Budget.input (StackHeader.payload 1) [eventNumber (.forget 0)])
  let cost := 3*(eventWord es).length+4*k.length+3
  have packed : Exec (erase other ++ scheduleAll ++ finishWire) r (e+h+cost) s :=
    exe_append (exe_append clear sweep) finish
  have selected := exe_no (shortcut target) constant _ no packed
  have good : one tokens (tops (verifiedRecords n k cnt cs)) = true := rfl
  have checked := exe_yes (one tokens) _ (constantWire (Budget.input (StackHeader.payload 0) [])) good
    (exe_append choose selected)
  have okFlag : one ok (tops (ready n k cnt cs)) = true := rfl
  have full : Exec (code target) ((runMachine (code target)).initial x.word).stack
      (a+(1+(u+(1+(v+(1+(e+h+cost)))+1))+1)) s :=
    exe_append parse (exe_yes _ _ _ okFlag (exe_append check checked))
  have run := exec_program full
  change (front target).Runs x.word _ (s output) at run
  rw [outputWord,← wire] at run
  obtain ⟨size,nsize,ksize,used⟩ := source_sizes x
  change (signedStream cs).length ≤ 2*L at size
  change n.length ≤ L at nsize
  change k.length ≤ L at ksize
  change lastCount (keysOf cs) ≤ 2*L at used
  have checkCap : u ≤ 12*(2*L)^2+22*(2*L)+9 := hu.trans
    (Nat.add_le_add_right (Nat.add_le_add (Nat.mul_le_mul_left 12 (Nat.pow_le_pow_left size 2))
      (Nat.mul_le_mul_left 22 size)) 9)
  have prod := Nat.mul_le_mul (Nat.add_le_add_right (Nat.mul_le_mul_left 6 nsize) 7) used
  have choiceCap : v ≤ (6*L+7)*(2*L)+3*L+9*L+7 := by omega
  have eraseCap : e ≤ 3*(L+a+u+v)+1 := by
    have z := bd other
    change (r other).length ≤ L+a+u+v at z
    dsimp only [e]
    omega
  have nf : count ≤ 3*L+1 := by
    have z := rawClauseWord_length x
    simpa only [count,cs,sourceClauses,List.length_map,Nat.add_le_add_iff_right] using Nat.mul_le_mul_left 3 z
  have wl := scheduler_wire_length target x.word
  rw [← rawWire_eq,wire] at wl
  change (StackLookup.field k++eventWord es).length ≤ 2360*(L+1) at wl
  rw [List.length_append] at wl
  have finishCap : cost ≤ 3*(2360*(L+1))+4*L+3 := by dsimp only [cost]; omega
  have limit := normal_clock_bound L a u v e count h cost ha checkCap choiceCap eraseCap nf hh finishCap
  exact ⟨_,by change _ ≤ normalFactor*(L+2)^3; omega,run⟩

#print axioms normal_run
end WidthPaper.ReadTwo.Complete.PhysicalScheduler
