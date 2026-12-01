import GateFramingCosts
import GateInputFrame

namespace WidthPaper.FinalHard.RawTableau.Framing
open WidthPaper.FinalHard.Blocks WidthPaper.ReductionComplete.Normalize
open RawTableau.AddressMachine
open Paper7.WordSimulation.MultiTape.CounterCode.Stmt.Emitter (Fee)
open Paper7.ReductionLanguages (PolyBound Verifier)
set_option autoImplicit false

theorem fee_mono (f : Fee) {a b : Nat} (h : a≤b) : f.eval a≤f.eval b := by
  induction f with
  | fixed n => exact le_rfl
  | input => exact h
  | add a b ih jh => exact Nat.add_le_add ih jh
  | mul a b ih jh => exact Nat.mul_le_mul ih jh

theorem fee_comp_poly (f : Fee) {p : Nat→Nat} (h : PolyBound p) :
    PolyBound (fun n=>f.eval (p n)) := by
  induction f with
  | fixed n => exact PolyBound.constant n
  | input => exact h
  | add a b ih jh => exact ih.add jh
  | mul a b ih jh => exact ih.mul jh

theorem comp_poly {p q : Nat→Nat} (hp : PolyBound p) (hq : PolyBound q) :
    PolyBound (fun n=>p (q n)) := by
  obtain ⟨C,d,c⟩ := hp
  obtain ⟨A,e,a⟩ := (PolyBound.constant C).mul ((hq.add (PolyBound.constant 1)).pow d)
  exact ⟨A,e,fun n=>(c (q n)).trans (a n)⟩

theorem gateStep_mono {n N : Nat} (h : n≤N) : GateWalk.stepFee n ≤ GateWalk.stepFee N := by
  have a := fee_mono predPrinter.fee h
  have b := fee_mono outPrinter.fee h
  have c : (2*n+1)^2 ≤ (2*N+1)^2 := Nat.pow_le_pow_left (by omega) 2
  unfold GateWalk.stepFee;omega

/-- Explicit polynomial in the *actual compact packet bit length*. No
oracle size bound for an abstract witness, LUT selector or output address. -/
def budget (V : Verifier) (N : Nat) : Nat :=
  (20*N+20) + (10*N+3) + headClock (3*N) +
    ((GateWalk.stepFee (2*N)+1)*N+1) + 5*(srcPort V).fee.eval N +
    5*predPrinter.fee.eval (2*N+5*(srcPort V).fee.eval N) +
    (unitCost (2*N)+(N*(unitCost N+6)+1))

theorem budget_poly (V : Verifier) : PolyBound (budget V) := by
  let c := PolyBound.constant
  let h := PolyBound.identity
  let p := ((c 20).mul h).add (c 20)
  let q := ((c 10).mul h).add (c 3)
  let two := (c 2).mul h
  let head := headClock_poly ((c 3).mul h)
  let loopP := (((comp_poly GateWalk.stepFee_poly two).add (c 1)).mul h).add (c 1)
  let ofee := (c 5).mul (fee_comp_poly (srcPort V).fee h)
  let pred := (c 5).mul (fee_comp_poly predPrinter.fee (two.add ofee))
  let trailer := (unitCost_poly two).add ((h.mul ((unitCost_poly h).add (c 6))).add (c 1))
  exact ((((((p.add q).add head).add loopP).add ofee).add pred).add trailer)

theorem budget_covers (V : Verifier) (N a n w m L F count outId : Nat)
    (ha : a≤N) (hn : n≤N) (hw : w≤N) (hm : m≤N) (hL : L≤N) (hF : F≤N)
    (hcount : count≤4*F+1) (hout : outId≤w+m) :
    InputFraming.framingCost a n + (6*F+2+count) + headClock (w+m+L) +
      ((GateWalk.stepFee (w+F)+1)*F+1) + 5*(srcPort V).fee.eval w +
      5*predPrinter.fee.eval (w+m+specOffset V w) + (unitCost outId+(L*(unitCost L+6)+1))
      ≤ budget V N := by
  have T : InputFraming.framingCost a n≤20*N+20 := by unfold InputFraming.framingCost;omega
  have H := headClock_mono (show w+m+L≤3*N by omega)
  have S := Nat.mul_le_mul (Nat.add_le_add_right (gateStep_mono (show w+F≤2*N by omega)) 1) hF
  have U := fee_mono (srcPort V).fee hw
  have O := offset_le_fee V w
  have P := fee_mono predPrinter.fee (show w+m+specOffset V w≤2*N+5*(srcPort V).fee.eval N by omega)
  have Z := unitCost_mono (show outId≤2*N by omega)
  have K := Nat.mul_le_mul hL (Nat.add_le_add_right (unitCost_mono hL) 6)
  unfold budget; omega

theorem budget_steps (V : Verifier) (N a n w m L F count outId : Nat)
    (ha : a≤N) (hn : n≤N) (hw : w≤N) (hm : m≤N) (hL : L≤N) (hF : F≤N)
    (hcount : count≤4*F+1) (hout : outId≤w+m)
    {t₁ t₂ t₃ t₄ t₅ t₆ t₇ : Nat}
    (r₁ : t₁≤InputFraming.framingCost a n) (r₂ : t₂≤6*F+2+count)
    (r₃ : t₃≤headClock (w+m+L)) (r₄ : t₄≤(GateWalk.stepFee (w+F)+1)*F+1)
    (r₅ : t₅≤5*(srcPort V).fee.eval w) (r₆ : t₆≤5*predPrinter.fee.eval (w+m+specOffset V w))
    (r₇ : t₇≤unitCost outId+(L*(unitCost L+6)+1)) :
    t₁+t₂+t₃+t₄+t₅+t₆+t₇≤budget V N := by
  apply le_trans _ (budget_covers V N a n w m L F count outId ha hn hw hm hL hF hcount hout)
  omega

#print axioms budget_poly
#print axioms budget_steps
end WidthPaper.FinalHard.RawTableau.Framing
