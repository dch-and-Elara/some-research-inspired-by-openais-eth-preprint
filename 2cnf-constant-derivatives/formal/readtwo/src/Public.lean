import ReadTwoComplete

namespace WidthPaper.ReadTwo.Complete.Acceptance
open PhysicalScheduler
set_option autoImplicit false

theorem coefficient : totalFactor = 608269662000000138310401 := by rfl

theorem decision (target : Bool) (w : Word) :
    ∃ b : Bool, (b = true ↔ RawReadTwoLanguage (bit target) w) ∧
      ∃ t ≤ 608269662000000138310401*(w.length+2)^3,
        (Program.then (front target) (solveEventWord target)).Runs w t [b] := by
  rw [← coefficient]
  exact raw_solver target w

example : RawPolynomialEndpoint := raw_polynomial_endpoint

#print axioms coefficient
#print axioms decision
#check decision
end WidthPaper.ReadTwo.Complete.Acceptance
