import DenseStackPlacement

set_option autoImplicit false

namespace WidthPaper.ReductionComplete.StackWire

open FinalHard.Blocks

/-- Regard the same transition table as a block that exposes the full
halted store. The lifting operation then places it inside a larger
primitive stack machine. -/
def asBlock (m : Machine) : Block m.work := ⟨m.states,m.start,m.action⟩

theorem primitive_frame {m : Machine} {start : Frame m} {t : Nat} {output : Word}
    (run : m.Runs start t output) :
    ∃ z, (asBlock m).Exec start.state start.stack t z ∧
      z (1 : Bank m.work) = output := by
  induction run with
  | halt h => exact ⟨_,.done h,rfl⟩
  | next h _ ih =>
    obtain ⟨z,tail,e⟩ := ih
    exact ⟨z,.step h tail,e⟩

theorem primitive_on_banks {m : Machine} {input output : Word} {t k : Nat}
    (f : Bank m.work ↪ Bank k) (outside : Store k)
    (run : m.Runs (m.initial input) t output) :
    ∃ z, (liftBlock f (asBlock m)).Run
        (liftStore f outside (m.initial input).stack) t z ∧
      z (f 1) = output ∧ ∀ j, (∀ i, f i ≠ j) → z j = outside j := by
  obtain ⟨z,hr,eq⟩ := primitive_frame run
  have runs := liftRun f outside hr
  refine ⟨_,runs,(liftStore_at f outside z 1).trans eq,?_⟩
  intro j untouched
  cases h : location f j with
  | none => simp [liftStore,h]
  | some i => exact False.elim (untouched i (location_some f h))

#print axioms primitive_frame
#print axioms primitive_on_banks

end WidthPaper.ReductionComplete.StackWire

