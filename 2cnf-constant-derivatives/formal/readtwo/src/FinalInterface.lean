import WireBound
import RawOccurrences

namespace WidthPaper.ReadTwo.Complete

set_option autoImplicit false

/-- Intended final public type. The contract quantifies over every raw
input independently for each target. It introduces no preprocessing
assumptions. -/
def RawPolynomialEndpoint : Prop :=
  ∃ p : Bool → Program, ∃ C d : Nat,
    ∀ target w, ∃ b : Bool, (b = true ↔ RawReadTwoLanguage (bit target) w) ∧
      ∃ t ≤ C*(w.length+2)^d, (p target).Runs w t [b]

/-- Exact handoff obligation for the physical scheduler. Its output embeds
binary budget and event codes only. Affordability tables are built by the
verified backend. -/
def SchedulerRuns (f : Bool → Program) (C d : Nat) : Prop :=
  ∀ target w, ∃ t ≤ C*(w.length+2)^d,
    (f target).Runs w t (requiredIntermediate target w)

/-- Composition pins down the budget, event and single-bit output interfaces.
This is a conditional assembly theorem. -/
theorem assemble_from_scheduler (f : Bool → Program) (C d : Nat)
    (verified : SchedulerRuns f C d) : RawPolynomialEndpoint := by
  let d' := max d 2
  let K := 24*2360^2
  refine ⟨fun b => .then (f b) (solveEventWord b), C+K+1,d',?_⟩
  intro target w
  obtain ⟨a,ha,hr⟩ := verified target w
  obtain ⟨b,hb,t,ht,hs⟩ := scheduler_wire_poly target w
  have hd : d ≤ d' := le_max_left ..
  have h₂ : 2 ≤ d' := le_max_right ..
  have h₀ : 0 < w.length+2 := by omega
  have ha' := ha.trans (Nat.mul_le_mul_left C (Nat.pow_le_pow_right h₀ hd))
  have ht' : t ≤ K*(w.length+2)^d' := ht.trans (Nat.mul_le_mul_left K (Nat.pow_le_pow_right h₀ h₂))
  have one : 1 ≤ (w.length+2)^d' := Nat.one_le_pow _ _ h₀
  refine ⟨b,hb,a+1+t,?_,.then hr hs⟩
  rw [Nat.add_mul,Nat.add_mul,Nat.one_mul]
  omega

#print axioms assemble_from_scheduler
end WidthPaper.ReadTwo.Complete
