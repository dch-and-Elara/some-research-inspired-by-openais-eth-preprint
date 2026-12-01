import TableauCanonicalFields
import GatePhysicalFields
set_option autoImplicit false
namespace WidthPaper.FinalHard.RawTableau.GateFields

open Paper7.WordSimulation Paper7.WordSimulation.MultiTape.RelativeSSA
open WidthPaper.Emitter WidthPaper.FinalHard.Blocks WidthPaper.FinalHard.Blocks.Block
open WidthPaper.ReductionComplete.Normalize WidthPaper.ReadTwo WidthPaper.ReductionComplete.StackWire
open RawTableau.CounterStack RawTableau.PhysicalFields

theorem addr_le (w m j r : Nat) (hj : j ≤ m) : addr w m j r ≤ w+m := by
  unfold addr
  split <;> rename_i hr
  · omega
  · split <;> omega

theorem outAddr_le (w m j : Nat) : outAddr w m j ≤ w+m := by unfold outAddr; omega

/-- Actual register-held global indices are exactly the indices of this gate.
The frozen emitter emits precisely these ordered fields without permuting tags. -/
theorem physical_gateFields_eq {d : Nat} (f : Bank d → Nat) (x y z : Bank d)
    (w m j : Nat) (g : Gate) (hx : f x = addr w m j g.x)
    (hy : f y = addr w m j g.y) (hz : f z = outAddr w m j) :
    (fourRows x y z (MultiTape.Interpreter.truth g.lut)).map (value f) = gateFields w m j g := by
  simp [fourRows,row,value,gateFields,gateRows,rowFields,literalRawFields,hx,hy,hz]

/-- The same run both writes the true 4-row packet and incurs a uniform physical
bit-clock. All dynamic literal numbers are read from unary registers; the block
for each of the finitely many LUT selectors is static. -/
theorem physical_gateFields_runs {d : Nat} (dst x y z : Bank d) (f : Bank d → Nat) (s : Store d)
    (w m j : Nat) (g : Gate) (hj : j ≤ m)
    (hx : f x = addr w m j g.x) (hy : f y = addr w m j g.y) (hz : f z = outAddr w m j)
    (live : ∀ i, i=x ∨ i=y ∨ i=z → i≠dst ∧ s i = marks (f i)) :
    ∃ t ≤ 28*(18*(w+m)+16*(8*(w+m+1)^2+2)+8)+1,
      (emitAll dst (fourRows x y z (MultiTape.Interpreter.truth g.lut))).Run
        (twoStores s PhysicalFields.blank) t
        (twoStores (put s dst ((fieldsWire (gateFields w m j g)).reverse++s dst)) PhysicalFields.blank) := by
  have good (i : Bank d) (hi : i=x ∨ i=y ∨ i=z) : i≠dst ∧ s i=marks (f i) ∧ f i≤w+m := by
    refine ⟨(live i hi).1,(live i hi).2,?_⟩
    rcases hi with rfl|rfl|rfl
    · rw [hx]; exact addr_le w m j g.x hj
    · rw [hy]; exact addr_le w m j g.y hj
    · rw [hz]; exact outAddr_le w m j
  obtain ⟨t,h,r⟩ := fourRows_runs dst x y z f s (MultiTape.Interpreter.truth g.lut) (w+m) good
  rw [physical_gateFields_eq f x y z w m j g hx hy hz] at r
  exact ⟨t,h,r⟩

end WidthPaper.FinalHard.RawTableau.GateFields
