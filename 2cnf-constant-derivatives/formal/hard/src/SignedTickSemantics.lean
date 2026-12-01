import SignedTickArithmetic
import TimedWalk

set_option autoImplicit false

namespace WidthPaper.ReductionComplete.Normalize

open SignedLift CopyParity CopyParity.CNF CNFLayout

open private WidthPaper.SignedLift.epoch from PortSchedule
open private WidthPaper.SignedLift.cell from TimedWalk

/-- Numeric branch description for a physical copy. A nonsentinel port
has the original host and position; all copies past the last port use
the real group-exit offset. -/
def clockSite {N L T S Δ : Nat} {E : List (Fin N × Fin N)}
    (stride : 2≤S) (fit : ∀ v, degree E v ≤ Δ) (size : L+1=block S Δ)
    (H : OldHosts E T) (v : Fin N) (j : Fin (L+1)) : Nat × Nat :=
  if j.val=0 then ((H.first v).val,0)
  else
    let d := deadline stride fit size v j
    if h : d<E.length then ((H.host ⟨d,h⟩).val,d+1)
    else ((H.last v).val,E.length+1)

theorem enterTick_as_scalar {N L T S Δ : Nat} {E : List (Fin N × Fin N)}
    (stride : 2≤S) (fit : ∀ v, degree E v ≤ Δ) (size : L+1=block S Δ)
    (H : OldHosts E T) (v : Fin N) (j : Fin (L+1)) :
    let r := clockSite stride fit size H v j
    (enterTick stride fit size H v j).val =
      tickValue r.1 (E.length+2) r.2 (N*(L+1)+1) (v.val*(L+1)+j.val) := by
  dsimp only
  unfold enterTick WidthPaper.SignedLift.cell tickValue
  have j0 : j.val = 0 ↔ j=0 := by
    constructor
    · intro q; exact Fin.ext q
    · intro q; rw [q]; rfl
  by_cases hj : j=0
  · simp [clockSite,enterEpoch,hj]
  · by_cases d : deadline stride fit size v j < E.length
    · simp [clockSite,j0,enterEpoch,hj,WidthPaper.SignedLift.epoch,d]
    · simp [clockSite,j0,enterEpoch,hj,WidthPaper.SignedLift.epoch,d]

theorem closeTick_as_scalar {N L T : Nat} {E : List (Fin N × Fin N)}
    (H : OldHosts E T) (v : Fin N) :
    (closeTick (L:=L) H v).val =
      tickValue (H.last v).val (E.length+2) (E.length+1) (N*(L+1)+1) (N*(L+1)) := by
  rfl

theorem edgeTick_as_scalar {N L T S Δ : Nat} {E : List (Fin N × Fin N)}
    (H : OldHosts E T) (i : Fin E.length) :
    (edgeTick (L:=L) (s:=S) (Δ:=Δ) H i).val =
      tickValue (H.host i).val (E.length+2) (i.val+1) (N*(L+1)+1) (N*(L+1)) := by
  rfl

#print axioms enterTick_as_scalar
#print axioms closeTick_as_scalar
#print axioms edgeTick_as_scalar

end WidthPaper.ReductionComplete.Normalize

