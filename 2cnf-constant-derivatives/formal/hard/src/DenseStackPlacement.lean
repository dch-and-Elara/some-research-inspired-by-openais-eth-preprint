import StackScans
import Mathlib.Tactic.FinCases

set_option autoImplicit false

namespace WidthPaper.ReductionComplete.StackWire

open FinalHard.Blocks

/-- Place a verified block on selected banks of a larger machine.
The inverse table is computed by finite search on the fixed bank set. -/
def location {a b : Nat} (f : Bank a ↪ Bank b) (j : Bank b) : Option (Bank a) :=
  (List.finRange (a+2)).find? (fun i => f i == j)

theorem location_some {a b : Nat} (f : Bank a ↪ Bank b) {i : Bank a} {j : Bank b}
    (h : location f j = some i) : f i = j := by
  have hit : (f i == j) = true := List.find?_some (p := fun k => f k == j) h
  exact beq_iff_eq.mp hit

@[simp] theorem location_image {a b : Nat} (f : Bank a ↪ Bank b) (i : Bank a) :
    location f (f i) = some i := by
  cases eq : location f (f i) with
  | none =>
    have h := List.find?_eq_none.mp eq i (List.mem_finRange i)
    simp at h
  | some j => rw [f.injective (location_some f eq)]

def liftStore {a b : Nat} (f : Bank a ↪ Bank b) (outside : Store b) (s : Store a) : Store b :=
  fun j => ((location f j).map s).getD (outside j)

@[simp] theorem liftStore_at {a b : Nat} (f : Bank a ↪ Bank b) (outside : Store b)
    (s : Store a) (i : Bank a) : liftStore f outside s (f i) = s i := by
  simp [liftStore]

def liftOps {a b : Nat} (f : Bank a ↪ Bank b) (ops : Ops a) : Ops b :=
  fun j => ((location f j).map ops).getD .keep

def liftBlock {a b : Nat} (f : Bank a ↪ Bank b) (B : Block a) : Block b :=
  ⟨B.states,B.entry,fun q v =>
    (B.action q (fun i => v (f i))).map (fun (r,op) => (r,liftOps f op))⟩

theorem liftExec {a b : Nat} (f : Bank a ↪ Bank b) (outside : Store b)
    {B : Block a} {q : Fin B.states} {s out : Store a} {t : Nat} (h : B.Exec q s t out) :
    (liftBlock f B).Exec q (liftStore f outside s) t (liftStore f outside out) := by
  have recover (s : Store a) : (fun i => tops (liftStore f outside s) (f i)) = tops s := by
    funext i
    simp [tops]
  induction h with
  | done h => exact .done (by simp only [liftBlock,recover,h,Option.map_none])
  | @step q q' s op t out h _ ih =>
    have hx : (liftBlock f B).action q (tops (liftStore f outside s)) =
        some (q',liftOps f op) := by simp only [liftBlock,recover,h,Option.map_some]
    apply Block.Exec.step hx
    have eq : update (liftOps f op) (liftStore f outside s) =
        liftStore f outside (update op s) := by
      funext j
      cases loc : location f j <;> simp [liftStore,liftOps,update,loc,StackOp.apply]
    rwa [eq]

theorem liftRun {a b : Nat} (f : Bank a ↪ Bank b) (outside : Store b)
    {B : Block a} {s out : Store a} {t : Nat} (h : B.Run s t out) :
    (liftBlock f B).Run (liftStore f outside s) t (liftStore f outside out) :=
  liftExec f outside h

#print axioms liftRun

end WidthPaper.ReductionComplete.StackWire

