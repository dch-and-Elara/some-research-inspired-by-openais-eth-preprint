import SourceCount
import GateSATBridge
import Mathlib.Data.Fintype.BigOperators

open Finset CNFTrace CNFCompiler

namespace WidthPaper.FinalEmitter

/-- The exact finite type of private clause sites has at most four rows
per actual gate plus the unique final pin. -/
theorem gate_rows_count {I : Type} [DecidableEq I] (g : Netlist I m) :
    Fintype.card (GateClauseIndex g) ≤ 4*m+1 := by
  classical
  change Fintype.card (((j : Fin m) × GateRow (g j)) ⊕ Unit) ≤ _
  rw [Fintype.card_sum,Fintype.card_sigma,Fintype.card_unit]
  apply Nat.add_le_add_right
  calc
    _ ≤ ∑ _ : Fin m, 4 := by
      apply sum_le_sum
      intro j _
      change Fintype.card ({w // w ∈ (g j).scope} → Bool) ≤ 4
      rw [Fintype.card_fun,Fintype.card_bool,Fintype.card_coe]
      exact Nat.pow_le_pow_right (by decide) (gate_input_count (g j))
    _ = _ := by simp [Nat.mul_comm]

theorem one_checked_size (s : SAT3) (h : live (CanonicalTrace.source s)) :
    (OneChecked (CanonicalTrace.source s) h).table.length ≤ 100*(s.word.length+2)^3 := by
  have H := canonical_schedule_cubic s (live_pos _ h) false
  rw [Emitter.scheduledNet_one] at H
  simpa only [Emitter.numberSchedule,List.size_toArray,List.length_map,emittedOne,OneChecked,
    checkedOne,certify] using H

theorem zero_checked_size (s : SAT3) (h : live (CanonicalTrace.source s)) :
    (ZeroChecked (CanonicalTrace.source s) h).table.length ≤ 100*(s.word.length+2)^3 := by
  have H := canonical_schedule_cubic s (live_pos _ h) true
  rw [Emitter.scheduledNet_zero] at H
  simpa only [Emitter.numberSchedule,List.size_toArray,List.length_map,emittedZero,ZeroChecked,
    checkedZero,certify] using H

theorem first_count_bound {I : Type} [Fintype I] [DecidableEq I] (c : Checked I) :
    FirstCount c ≤ 2*Fintype.card I + 15*c.table.length + 6 := by
  classical
  have hr := gate_rows_count c.gates
  have hp (n : Nat) : padCount n ≤ 3 := by unfold padCount; split <;> (try split) <;> omega
  have he : FirstCount c =
      3*c.table.length + 2*Fintype.card I + 3*Fintype.card (GateClauseIndex c.gates) +
        padCount (Fintype.card (GateHidden c)) := by
    unfold FirstCount Helpers Padding GateHidden NetHiddenType Auxiliary Wire
    simp only [Fintype.card_sum,Fintype.card_fin]
    omega
  rw [he]
  have h := hp (Fintype.card (GateHidden c))
  omega

end WidthPaper.FinalEmitter
