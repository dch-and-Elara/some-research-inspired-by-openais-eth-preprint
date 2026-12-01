import ScheduleCrownOffsets

set_option autoImplicit false

namespace WidthPaper.ReductionComplete.Normalize

open FinalHard.Blocks StackWire ReadTwo FinalTail

/-- Numeric crown fields from the primitive stack writer match the
vertex count and budget of the actual tail layout. -/
theorem crownOffsetDimensions_exact (g : Emitter.RawLayout) (inputs n : Nat) (zero : Bool) :
    let m := helperCount g inputs
    let out := crownOffsetResult (g.n+padding g inputs) m n (Nat.clog 2 m) zero
    out 12 = marks (tailFields g inputs n zero).n ∧
      out 13 = marks (tailFields g inputs n zero).k := by
  dsimp only
  obtain ⟨vertices,budget⟩ := tail_dimensions g inputs n zero
  rw [vertices,budget]
  let m := helperCount g inputs
  let q := Nat.clog 2 m
  have gCount : guardCount m = 3+6*q := by unfold guardCount; dsimp only [q]; omega
  rw [show guardCount (helperCount g inputs) = 3+6*Nat.clog 2 (helperCount g inputs) from gCount]
  exact ⟨rfl,rfl⟩

#print axioms crownOffsetDimensions_exact

end WidthPaper.ReductionComplete.Normalize

