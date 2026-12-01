import SignedIntervalRecord
import SignedHostBagScan

set_option autoImplicit false

namespace WidthPaper.ReductionComplete.Normalize

open FinalHard.Blocks StackWire ReadTwo

structure NumericInterval where
  id : Nat
  enterAt : Nat
  stopAt : Nat

def NumericInterval.word (r : NumericInterval) : Word :=
  intervalRecord r.id r.enterAt r.stopAt

def NumericInterval.active (r : NumericInterval) (t : Nat) : Bool :=
  decide (r.enterAt ≤ t ∧ t ≤ r.stopAt)

def intervalTable (xs : List NumericInterval) : Word :=
  xs.flatMap NumericInterval.word

def readIntervalRecord : Block 12 :=
  (readBagNatural 3 (by decide) (by decide)).seq
    ((readBagNatural 4 (by decide) (by decide)).seq (readBagNatural 5 (by decide) (by decide)))

def loadedInterval (s : Store 12) (r : NumericInterval) (rest : Word) : Store 12 :=
  put (put (put (put s 0 rest) 3 (marks r.id)) 4 (marks r.enterAt)) 5 (marks r.stopAt)

/-- Physically parse one interval written by writeIntervalRecord, preserving
the source tick and all unrelated state. -/
theorem readIntervalRecord_runs (s : Store 12) (r : NumericInterval) (tail : Word)
    (read : s 0 = r.word++tail) (h3 : s 3 = []) (h4 : s 4 = []) (h5 : s 5 = []) :
    readIntervalRecord.Run s (2*(r.id+r.enterAt+r.stopAt)+12) (loadedInterval s r tail) := by
  let w₂ := scalarRecord (.inr r.stopAt)++tail
  let w₁ := scalarRecord (.inr r.enterAt)++w₂
  let p := put (put s 0 w₁) 3 (marks r.id)
  let q := put (put p 0 w₂) 4 (marks r.enterAt)
  have lay : s 0 = scalarRecord (.inr r.id)++w₁ := by
    simpa only [NumericInterval.word,intervalRecord,w₁,w₂,List.append_assoc] using read
  have A := readBagNatural_runs 3 (by decide) (by decide) s r.id w₁ lay h3
  have P0 : p 0 = w₁ := (put_other _ (by decide) _).trans (put_here ..)
  have P4 : p 4 = [] := (put_other _ (by decide) _).trans ((put_other _ (by decide) _).trans h4)
  have B := readBagNatural_runs 4 (by decide) (by decide) p r.enterAt w₂ P0 P4
  have Q0 : q 0 = w₂ := (put_other _ (by decide) _).trans (put_here ..)
  have Q5 : q 5 = [] :=
    (put_other _ (by decide) _).trans ((put_other _ (by decide) _).trans
      ((put_other _ (by decide) _).trans ((put_other _ (by decide) _).trans h5)))
  have C := readBagNatural_runs 5 (by decide) (by decide) q r.stopAt tail Q0 Q5
  have R := Block.seq_run A (Block.seq_run B C)
  have time : (2*r.id+4)+((2*r.enterAt+4)+(2*r.stopAt+4))=
    2*(r.id+r.enterAt+r.stopAt)+12 := by omega
  rw [time] at R
  have e : put (put q 0 tail) 5 (marks r.stopAt) = loadedInterval s r tail := by
    dsimp only [q,p,loadedInterval]
    rw [put_commute _ 4 0 _ _ (by decide),put_again,
      put_commute _ 3 0 _ _ (by decide),put_again]
  rw [e] at R
  exact R

#print axioms readIntervalRecord_runs
end WidthPaper.ReductionComplete.Normalize
