import HardRelativeSAT
import Paper7.WordMultiTapeUniformTableau

namespace WidthPaper.VII

open Paper7.WordSimulation
open Paper7.WordSimulation.MultiTape
open Paper7.WordSimulation.MultiTape.UniformTableau

/-- Select one actual clocked machine column and use exactly the CNF words
of the local binary SAT language. -/
def tableauSAT {q k : Nat} (M : MultiTape.Machine q k 2) (ctrl : Fin q → Bool)
    (clock : Paper7.WordSimulation.MultiTape.CounterCode.Stmt.Emitter.Term 1)
    (n : Nat) (col : Col q k 2 (Fixed.windowWidth clock n)) : SAT3 :=
  satInstance (RelativeFile.selectCircuit n (Fixed.space M ctrl clock n)
    (Fixed.gates M ctrl clock n) (Fixed.port M ctrl clock n col))

theorem tableauSAT_word_iff {q k : Nat} (M : MultiTape.Machine q k 2) (ctrl : Fin q → Bool)
    (clock : Paper7.WordSimulation.MultiTape.CounterCode.Stmt.Emitter.Term 1)
    (n : Nat) (col : Col q k 2 (Fixed.windowWidth clock n)) :
    SAT3Language (tableauSAT M ctrl clock n col).word ↔
      ∃ bits : Fin n → Bool,
        pin (-(clock.eval (Fixed.values n):Int))
          (MultiTape.run M (MultiTape.initial (binaryStart ctrl k n) bits)
            (clock.eval (Fixed.values n))) col = true := by
  unfold tableauSAT
  rw [RelativeFile.read_file_sat_iff]
  apply exists_congr
  intro bits
  have hm := Fixed.meaning M ctrl clock n bits col
  exact Iff.of_eq (congrArg (· = true) hm)

end WidthPaper.VII

#print axioms WidthPaper.VII.tableauSAT_word_iff

