import UniformTableauSAT
import PinRawInput

namespace WidthPaper.VII

open Paper7.WordSimulation
open Paper7.WordSimulation.MultiTape
open Paper7.WordSimulation.MultiTape.UniformTableau

set_option autoImplicit false

variable {q k : Nat}

private abbrev Term1 := MultiTape.CounterCode.Stmt.Emitter.Term 1

def pinnedTableauSAT (M : MultiTape.Machine q k 2) (ctrl : Fin q → Bool)
    (clock : Term1) (w : Word) (width : Nat)
    (col : Col q k 2 (Fixed.windowWidth clock (w.length+width))) : SAT3 :=
  pinInputs (RelativeFile.selectCircuit (w.length+width)
    (Fixed.space M ctrl clock (w.length+width)) (Fixed.gates M ctrl clock (w.length+width))
    (Fixed.port M ctrl clock (w.length+width) col)) w (Nat.le_add_right _ _)

theorem pinnedTableauSAT_word_iff (M : MultiTape.Machine q k 2) (ctrl : Fin q → Bool)
    (clock : Term1) (w : Word) (width : Nat)
    (col : Col q k 2 (Fixed.windowWidth clock (w.length+width))) :
    let n := w.length+width
    SAT3Language (pinnedTableauSAT M ctrl clock w width col).word ↔
      ∃ payload : Fin width → Bool, pin (-(clock.eval (Fixed.values n):Int))
        (MultiTape.run M (MultiTape.initial (binaryStart ctrl k n) (Fin.append w.get payload))
          (clock.eval (Fixed.values n))) col = true := by
  dsimp only
  rw [pinnedTableauSAT,pinInputs_word_iff]
  have eq_eval (a : Fin (w.length+width) → Bool) :
      (RelativeFile.selectCircuit (w.length+width) (Fixed.space M ctrl clock (w.length+width))
        (Fixed.gates M ctrl clock (w.length+width))
        (Fixed.port M ctrl clock (w.length+width) col)).eval a =
      pin (-(clock.eval (Fixed.values (w.length+width)):Int))
        (MultiTape.run M (MultiTape.initial (binaryStart ctrl k (w.length+width)) a)
          (clock.eval (Fixed.values (w.length+width)))) col :=
    (RelativeFile.selectCircuit_eval _ _ _ _ a).trans (Fixed.meaning M ctrl clock _ a col)
  constructor
  · rintro ⟨a,ha,hprefix⟩
    let suffix (i : Fin width) := a (Fin.natAdd w.length i)
    have he : Fin.append w.get suffix = a := by
      funext i
      refine Fin.addCases (fun j => ?_) (fun j => ?_) i
      · rw [Fin.append_left]
        exact (hprefix j).symm
      · rw [Fin.append_right]
    exact ⟨suffix,he.symm ▸ (eq_eval a ▸ ha)⟩
  · rintro ⟨suffix,hs⟩
    refine ⟨Fin.append w.get suffix,(eq_eval _).symm ▸ hs,?_⟩
    intro i
    change Fin.append w.get suffix (Fin.castAdd width i) = _
    rw [Fin.append_left]

end WidthPaper.VII

#print axioms WidthPaper.VII.pinnedTableauSAT_word_iff

