import SignedMachineScope
import ScheduleBagFields

set_option autoImplicit false

namespace WidthPaper.ReductionComplete.Normalize

open FinalHard.Blocks StackWire ReadTwo

/-- Three tagged scalar fields, in true left-to-right order, per interval. -/
def intervalRecord (id first last : Nat) : Word :=
  scalarRecord (.inr id)++scalarRecord (.inr first)++scalarRecord (.inr last)

def writeIntervalRecord : Block 12 :=
  (copyScalarAt 3 8 7 9 (by decide) (by decide) (by decide)).seq
    ((copyScalarAt 4 8 7 9 (by decide) (by decide) (by decide)).seq
      (copyScalarAt 5 8 7 9 (by decide) (by decide) (by decide)))

/-- Physically write a single computed interval's ID and closed boundaries.
The registers are retained, scratch stays blank, and the reverse output
stream is extended in exact record order. -/
theorem writeIntervalRecord_runs (s : Store 12) (id first last : Nat)
    (ri : s 3 = marks id) (rf : s 4 = marks first) (rl : s 5 = marks last)
    (tmp : s 7 = []) (blank : s 9 = []) :
    writeIntervalRecord.Run s (8*(id+first+last)+18)
      (put s 8 ((intervalRecord id first last).reverse++s 8)) := by
  let a := put s 8 ((scalarRecord (.inr id)).reverse++s 8)
  let b := put a 8 ((scalarRecord (.inr first)).reverse++a 8)
  have A := copyScalarAt_runs (3 : Bank 12) 8 7 9
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) s id ri tmp blank
  have ft : a 7 = [] := (put_other _ (by decide) _).trans tmp
  have fb : a 9 = [] := (put_other _ (by decide) _).trans blank
  have B := copyScalarAt_runs (4 : Bank 12) 8 7 9
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) a first
    ((put_other _ (by decide) _).trans rf) ft fb
  have C := copyScalarAt_runs (5 : Bank 12) 8 7 9
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) b last
    ((put_other _ (by decide) _).trans ((put_other _ (by decide) _).trans rl))
    ((put_other _ (by decide) _).trans ft) ((put_other _ (by decide) _).trans fb)
  have R := Block.seq_run A (Block.seq_run B C)
  have t : (8*id+6)+((8*first+6)+(8*last+6))=8*(id+first+last)+18 := by omega
  rw [t] at R
  have e : put b 8 ((scalarRecord (.inr last)).reverse++b 8) =
      put s 8 ((intervalRecord id first last).reverse++s 8) := by
    have af : a 8 = (scalarRecord (.inr id)).reverse++s 8 := put_here ..
    have bf : b 8 = (scalarRecord (.inr first)).reverse++a 8 := put_here ..
    rw [bf,af]
    dsimp only [b,a]
    rw [put_again,put_again]
    simp only [intervalRecord,List.reverse_append,List.append_assoc]
  rw [e] at R
  exact R

#print axioms writeIntervalRecord_runs
end WidthPaper.ReductionComplete.Normalize
