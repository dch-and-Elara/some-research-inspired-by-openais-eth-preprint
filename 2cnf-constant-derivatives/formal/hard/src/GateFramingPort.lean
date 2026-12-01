import GateFraming
import GateResident
namespace WidthPaper.FinalHard.RawTableau.Framing
open Paper7.WordSimulation Paper7.WordSimulation.MultiTape Paper7.WordSimulation.MultiTape.UniformTableau
open Paper7.WordSimulation.MultiTape.CounterCode.Stmt.Emitter
open WidthPaper.VII WidthPaper.FinalHard.Blocks WidthPaper.FinalHard.Blocks.Block
open WidthPaper.ReductionComplete.Normalize WidthPaper.ReadTwo WidthPaper.ReductionComplete.StackWire
open RawTableau.CounterStack RawTableau.AddressMachine RawTableau.GateFields
open Paper7.ReductionLanguages (Verifier)
set_option autoImplicit false

/-- A source-level arithmetic expression for the original accepted output wire:
its space and its final accepting-register address come from the VERY SAME
frozen verifier and clock as the table. -/
def offsetTerm {q k : Nat} (M : MultiTape.Machine q k 2) (ctrl : Fin q → Bool) (clock : Term 1)
    (accept : Fin q) : Term 1 :=
  let n := Fixed.lengthTerm
  let base := baseTerm q k 2 n clock (window n clock)
  ((memWidth M ctrl n clock).minus (.constant 1)).minus (regTerm base accept)

def offsetVal {q k : Nat} (M : MultiTape.Machine q k 2) (ctrl : Fin q → Bool) (clock : Term 1)
    (accept : Fin q) (w : Nat) : Nat :=
  Fixed.space M ctrl clock w-1-(Fixed.port M ctrl clock w (.inl accept)).val

theorem offsetTerm_eval {q k : Nat} (M : MultiTape.Machine q k 2) (ctrl : Fin q → Bool) (clock : Term 1)
    (accept : Fin q) (w : Nat) :
    (offsetTerm M ctrl clock accept).eval (Fixed.values w) = offsetVal M ctrl clock accept w := by
  change (memWidth M ctrl Fixed.lengthTerm clock).eval (Fixed.values w)-1-
        (regTerm (baseTerm q k 2 Fixed.lengthTerm clock (window Fixed.lengthTerm clock)) accept).eval (Fixed.values w)
    = Fixed.space M ctrl clock w-1-Fixed.addr clock w (.inl accept)
  rw [reg_value,base_value]
  rfl

def specOffset (V : Verifier) (w : Nat) := offsetVal V.decider.machine V.decider.control (verifierClock V) V.decider.accept w
def srcPort (V : Verifier) := AddressMachine.unary (offsetTerm V.decider.machine V.decider.control (verifierClock V) V.decider.accept)
def argsOne : Fin 1 ↪ Bank 12 := ⟨fun _=>5, fun _ _ _=>Subsingleton.elim ..⟩
def rawPort (V : Verifier) : Block (12+(srcPort V).scratch+2) :=
  Resident.resident (srcPort V) argsOne 2 (by decide) (le_refl _)

theorem offset_runs (V : Verifier) (w : Nat) (s : Store 12) (h : s 5=marks w) (empty : s 2=[]) :
    ∃ t≤5*(srcPort V).fee.eval w,
      (rawPort V).Run (twoStores s (Resident.blank (srcPort V).scratch)) t
        (twoStores (put s 2 (marks (specOffset V w))) (Resident.blank (srcPort V).scratch)) := by
  have rep (i : Fin 1) : s (argsOne i)=marks (Fixed.values w i) := h
  obtain ⟨t,ht,r⟩ := Resident.resident_runs (srcPort V) argsOne 2 (by decide)
    (le_refl _) (Fixed.values w) w (fun _=>le_refl _) s rep
  have txt : ((srcPort V).text (Fixed.values w)).length=specOffset V w := by
    simp only [srcPort,AddressMachine.unary_text,List.length_replicate,specOffset,offsetTerm_eval]
  rw [txt,empty,List.append_nil] at r
  exact ⟨t,ht,r⟩

def makeOutputId := Resident.readyPred true 9 (by decide)
theorem outputId_runs (w m off : Nat) (s : Store 12) (hw : s 5=marks w) (hm : s 6=marks m)
    (done_ : s 7=marks m) (ro : s 2=marks off) (empty : s 9=[]) :
    ∃ t≤5*predPrinter.fee.eval (w+m+off),
      makeOutputId.Run (twoStores s (Resident.blank Resident.addressSpace)) t
        (twoStores (put s 9 (marks (addr w m m off))) (Resident.blank Resident.addressSpace)) := by
  let v : Fin 4→Nat := ![w,m,m,off]
  have hv (i : Fin 4) : s (Resident.inputs true i)=marks (v i) := by
    fin_cases i <;> first | exact hw | exact hm | exact done_ | exact ro
  have cap (i : Fin 4) : v i≤w+m+off := by fin_cases i <;> simp [v] <;> omega
  obtain ⟨t,ht,r⟩ := Resident.readyPred_runs true 9 (by decide) v _ cap s hv
  rw [empty,List.append_nil] at r;exact ⟨t,ht,r⟩

#print axioms offset_runs
#print axioms outputId_runs
end WidthPaper.FinalHard.RawTableau.Framing
