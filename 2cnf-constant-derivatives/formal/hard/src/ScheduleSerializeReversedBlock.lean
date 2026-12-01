import ScheduleLayoutSerialize
import ScheduleSource

set_option autoImplicit false

namespace WidthPaper.ReductionComplete.Normalize

open ReadTwo FinalHard.Blocks StackWire Emitter

open private WidthPaper.ReductionComplete.Normalize.finishReversedWord
  WidthPaper.ReductionComplete.Normalize.finishReversedWord_runs from ScheduleSource

def serializeReversedLayoutBlock {d : Nat} (B : Block d) (src : Bank d) : Machine :=
  serializeProducedLayout (.primitive (WidthPaper.ReductionComplete.Normalize.finishReversedWord B src))

theorem serializeReversedLayoutBlock_runs {d : Nat} (B : Block d) (src : Bank d)
    (notInput : src ≠ 0) (notOutput : src ≠ 1) (w : Word) (x : PathInstance)
    (q : Store d) (u T : Nat) (cap : u ≤ T)
    (run : B.Run (B.machine.initial w).stack u q) (read : q src = (scalarStream (pathScalars x)).reverse) :
    ∃ t ≤ serializeProducedBudget (7*T+2),
      (serializeReversedLayoutBlock B src).Runs ((serializeReversedLayoutBlock B src).initial w) t x.word := by
  let producer := Program.primitive (WidthPaper.ReductionComplete.Normalize.finishReversedWord B src)
  obtain ⟨v,hv,R⟩ := WidthPaper.ReductionComplete.Normalize.finishReversedWord_runs
    B src notOutput notInput w (scalarStream (pathScalars x)) q u run read
  have le := hv.trans (Nat.add_le_add_right (Nat.mul_le_mul_left 7 cap) 2)
  have produce : producer.Runs w v (scalarStream (pathScalars x)) := .primitive R
  exact serializeProducedLayout_runs producer w x v (7*T+2) le produce

#print axioms serializeReversedLayoutBlock_runs

/-- Discharge serialization while keeping the concrete block
parameter abstract from the witness and the checked postcondition. -/
theorem serializeReversedLayoutWitness {d : Nat} (B : Block (d+14)) (w : Word) (T : Nat)
    (P : PathInstance → Prop)
    (hasFields : ∃ x : PathInstance, P x ∧ ∃ t ≤ T, ∃ q : Store (d+14),
      B.Run (B.machine.initial w).stack t q ∧
      q (nextBanks d 12 8) = (scalarStream (pathScalars x)).reverse) :
    ∃ x : PathInstance, P x ∧ ∃ t ≤ serializeProducedBudget (7*T+2),
      (serializeReversedLayoutBlock B (nextBanks d 12 8)).Runs
        ((serializeReversedLayoutBlock B (nextBanks d 12 8)).initial w) t x.word := by
  obtain ⟨x,hx,t,ht,q,A,read⟩ := hasFields
  have h₀ : (nextBanks d 12) 8 ≠ 0 := (bank_groups_disjoint (0 : Bank d) (8 : Bank 12)).symm
  have h₁ : (nextBanks d 12) 8 ≠ 1 := (bank_groups_disjoint (1 : Bank d) (8 : Bank 12)).symm
  exact ⟨x,hx,serializeReversedLayoutBlock_runs B (nextBanks d 12 8) h₀ h₁ w x q t T ht A read⟩

#print axioms serializeReversedLayoutWitness

end WidthPaper.ReductionComplete.Normalize

