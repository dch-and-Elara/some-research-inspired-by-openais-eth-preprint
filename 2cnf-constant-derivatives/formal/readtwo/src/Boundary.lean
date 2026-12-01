import Backend
import RawInvariantSound
import ReadTwoStackRawFinish

namespace WidthPaper.ReadTwo.Complete

set_option autoImplicit false
set_option exponentiation.threshold 300

noncomputable def matchingCode (e : Event) : EventCode :=
  Classical.choose (decodeEvent_surjective e)

@[simp] theorem matchingCode_spec (e : Event) : decodeEvent (matchingCode e) = e :=
  Classical.choose_spec (decodeEvent_surjective e)

theorem matches_events (es : List Event) : (es.map matchingCode).map decodeEvent = es := by
  simp [List.map_map,Function.comp_def]

/-- Specification of the intermediate word at the scheduler boundary.
The physical backend itself computes all affordability data. -/
noncomputable def requiredIntermediate (target : Bool) (w : Word) : Word :=
  let prep := StackDP.prepareRaw target w
  Budget.input (StackHeader.payload prep.2) (prep.1.map matchingCode)

theorem required_event_bound (target : Bool) (w : Word) :
    ((StackDP.prepareRaw target w).1.map matchingCode).length ≤ 9*w.length+3 := by
  simpa using StackDP.prepareRaw_events target w

/-- Semantic endpoint for both targets. It executes the budget conversion
and DP on the exact scheduler wire. No DP table is part of that wire. -/
theorem scheduler_wire_solves (target : Bool) (w : Word) :
    ∃ b : Bool, (b = true ↔ RawReadTwoLanguage (bit target) w) ∧
      ∃ t ≤ 24*((requiredIntermediate target w).length+2)^2,
        (solveEventWord target).Runs (requiredIntermediate target w) t [b] := by
  let prep := StackDP.prepareRaw target w
  obtain ⟨t,ht,hr⟩ := solveEventWord_runs target (StackHeader.payload prep.2)
    (prep.1.map matchingCode)
  have hread : readDigits 0 (StackHeader.payload prep.2) = prep.2 := toDigits_read _
  rw [matches_events,hread] at hr
  have eq : executableAccept prep.1 target prep.2 = wordDecision target w :=
    StackDP.prepareRaw_equation target w
  rw [eq] at hr
  exact ⟨wordDecision target w,wordDecision_spec target w,t,ht,hr⟩

#print axioms scheduler_wire_solves

end WidthPaper.ReadTwo.Complete
