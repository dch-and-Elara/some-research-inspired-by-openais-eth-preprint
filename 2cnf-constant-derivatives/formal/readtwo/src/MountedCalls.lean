import PhysicalScheduler
import BlockInvoke
import RawHostBound

namespace WidthPaper.ReadTwo.Complete.PhysicalScheduler
open StackBlocks
open BodyMachine (signedStream signedClause)
set_option autoImplicit false
set_option maxHeartbeats 1800000

private theorem host_wiring (j : Fin 6) : portOf hostPorts (hostPorts j) = some j := by
  fin_cases j <;> rfl

def afterHost (key : Word) (cs : List NumClause) : Frame HostMachine.machine :=
  match pluck (containsId key) cs with
  | none => HostMachine.cfg (HostMachine.label 2 13) (HostMachine.cut (StableCut.frame 13 (signedStream cs) [] [] [] []).stack)
  | some (cl,rest) => HostMachine.cfg (HostMachine.label 2 12) (HostMachine.cut (StableCut.frame 12 (signedStream rest) [] [] [] (signedClause cl)).stack)

/-- This is the host block with the production scheduler's actual ports.
The arbitrary bank outside the mounted registers includes the reversed
event stream, anchor, tip, side, and binary budget. -/
theorem physical_host_call (x : Raw2CNF) (key : Word) (cs : List NumClause) (outside : Bank Word)
    (sub : cs.Sublist (x.clauses.map (List.map recordOf)))
    (used : key ∈ keysOf (x.clauses.map (List.map recordOf))) :
    ∃ t ≤ 1400*(x.word.length+1)+2, Exec (invoke HostMachine.machine hostPorts)
      (mounted hostPorts outside (HostMachine.start key cs).stack) t
      (mounted hostPorts outside (afterHost key cs).stack) := by
  obtain ⟨s,hs,g,steps,post⟩ := HostMachine.charge_to_raw x key cs sub used
  have he : g = afterHost key cs := by
    unfold afterHost
    cases eq : pluck (containsId key) cs with
    | none => simpa only [eq] using post
    | some data => obtain ⟨c,rest⟩ := data; simpa only [eq] using post
  subst g
  have halt : HostMachine.machine.action (afterHost key cs).state
      (fun j => ((afterHost key cs).stack j).head?) = none := by
    unfold afterHost
    cases pluck (containsId key) cs with
    | none => change HostMachine.machine.action (HostMachine.label 2 13) _ = none; rfl
    | some data => obtain ⟨c,rest⟩ := data; change HostMachine.machine.action (HostMachine.label 2 12) _ = none; rfl
  refine ⟨1+s+1,by omega,?_⟩
  exact exe_invoke HostMachine.machine hostPorts outside (fun _ => keeps) host_wiring _ steps halt

/-- The occurrence subcall in the executable scheduler. It returns its
actual terminal registers, including any residual scratch, and a bound
on each residual. Its success token and unary count come from this run. -/
theorem physical_occurrence_call (keys : List Word) (outside : Bank Word) :
    ∃ t ≤ 12*(OccurrenceBank.keysWord keys).length^2+3, ∃ g : Frame OccurrenceBank.machine,
      Exec (invoke OccurrenceBank.machine occurrencePorts)
        (mounted occurrencePorts outside (OccurrenceBank.machine.initial (OccurrenceBank.keysWord keys)).stack)
        t (mounted occurrencePorts outside g.stack) ∧
      ((g.stack 1).head? = some true ↔ ∀ k, keys.count k ≤ 2) ∧
      ((∀ k, keys.count k ≤ 2) → g.stack 1 = true::List.replicate (lastCount keys) true) ∧
      ∀ j, (g.stack j).length ≤ (OccurrenceBank.keysWord keys).length+t := by
  obtain ⟨s,hs,bits,run,ok,count⟩ := OccurrenceBank.physical_read_two_and_distinct keys
  cases run with
  | primitive hr =>
    obtain ⟨v,g,rfl,steps,halt,out,height⟩ := HostMachine.prefixOfRun hr
    change g.stack (1 : Fin 5) = bits at out
    have w (j : Fin 5) : portOf occurrencePorts (occurrencePorts j) = some j := by fin_cases j <;> rfl
    refine ⟨1+v+1,by omega,g,exe_invoke _ _ outside (fun _ => keeps) w _ steps halt,?_,?_,?_⟩
    · rw [out]; exact ok
    · rw [out]; exact count
    · intro j
      have h := height j
      have h0 : ((OccurrenceBank.machine.initial (OccurrenceBank.keysWord keys)).stack j).length ≤
          (OccurrenceBank.keysWord keys).length := by fin_cases j <;> simp [Machine.initial]
      omega

#print axioms physical_host_call
#print axioms physical_occurrence_call
end WidthPaper.ReadTwo.Complete.PhysicalScheduler
