import HardTableauSAT
import CircuitSATWord
import Paper7.ReductionPolynomialSize

namespace WidthPaper.VII

open Paper7.WordSimulation
open Paper7.WordSimulation.MultiTape
open Paper7.WordSimulation.MultiTape.UniformTableau
open Paper7.ReductionLanguages (PolyBound)

private abbrev Term1 := MultiTape.CounterCode.Stmt.Emitter.Term 1

/-- An ordinary tableau writer for a fixed ordinary machine. The same
file is parsed and decoded in the SAT semantics proved here. -/
theorem uniform_tableau_sat (M : MultiTape.Machine q k 2) (ctrl : Fin q → Bool) (clock : Term1) :
    ∃ C e : Nat, ∀ n, ∀ col : Col q k 2 (Fixed.windowWidth clock n), ∃ t ≤ C*(n+1)^e,
      let P := Fixed.writer M ctrl clock
      let G := Fixed.gates M ctrl clock n
      let out := Fin.last (1+P.scratch)
      let S := MultiTape.run (Fixed.machine M ctrl clock) (Fixed.input M ctrl clock n) t
      S.head out = ((RelativeSSA.file G).length : Int) ∧
      (∀ z j, S.tape out z j.castSucc =
        RelativeSSA.digits (Streaming.sym .blank (RelativeSSA.file G) z) j) ∧
      (Fixed.machine M ctrl clock).table[code (MultiTape.read S)] = none ∧
      RelativeSSA.parse (.first 0) (RelativeSSA.file G) = some G ∧
      RelativeSSA.Valid (n+1) G ∧
      (SAT3Language (tableauSAT M ctrl clock n col).word ↔
      ∃ bits : Fin n → Bool, pin (-(clock.eval (Fixed.values n):Int))
          (MultiTape.run M (MultiTape.initial (binaryStart ctrl k n) bits)
            (clock.eval (Fixed.values n))) col = true) := by
  obtain ⟨C,e,h⟩ := Fixed.uniform M ctrl clock
  refine ⟨C,e,fun n col => ?_⟩
  obtain ⟨t,ht,hhead,htape,hstop,hparse,hvalid,_,_,_⟩ := h n
  exact ⟨t,ht,hhead,htape,hstop,hparse,hvalid,tableauSAT_word_iff M ctrl clock n col⟩

theorem tableau_size_bound (M : MultiTape.Machine q k 2) (ctrl : Fin q → Bool) (clock : Term1) :
    ∃ C e : Nat, ∀ n, ∀ col : Col q k 2 (Fixed.windowWidth clock n),
      (tableauSAT M ctrl clock n col).word.length ≤ C*(n+1)^e := by
  obtain ⟨a,b,h⟩ := Fixed.uniform M ctrl clock
  let U := fun n : Nat => n+4*(1+a*(n+1)^b)+4
  have hu : PolyBound U := by
    apply PolyBound.add
    · apply PolyBound.add PolyBound.identity
      exact (PolyBound.constant 4).mul ((PolyBound.constant 1).add ⟨a,b,fun _ => le_rfl⟩)
    · exact PolyBound.constant 4
  obtain ⟨C,e,hpoly⟩ :=
    (((PolyBound.constant 8).mul (hu.pow 2)).add ((PolyBound.constant 19).mul hu)).add
      (PolyBound.constant 6)
  refine ⟨C,e,fun n col => ?_⟩
  obtain ⟨t,ht,_,_,_,_,_,hg,hfile,_⟩ := h n
  let c := RelativeFile.selectCircuit n (Fixed.space M ctrl clock n)
    (Fixed.gates M ctrl clock n) (Fixed.port M ctrl clock n col)
  have hG : c.gates ≤ 1+a*(n+1)^b := by
    rw [RelativeFile.selectCircuit_gates]
    exact Nat.add_le_add_left (hg.trans (hfile.trans ht)) 1
  have hc : (satInstance c).clauses.length ≤ 4*c.gates+1 := WidthPaper.VII.clause_size c
  have hvar : (satInstance c).n ≤ U n := by change n+c.gates ≤ _; dsimp [U]; omega
  have hca : (satInstance c).clauses.length ≤ U n := by dsimp [U]; omega
  have hw := WidthPaper.FromCircuit.sat_word_bound (satInstance c) (U n) hvar hca (by dsimp [U]; omega)
  have hsize : (satInstance c).word.length ≤ 8*(U n)^2+19*U n+6 := by
    convert hw using 1
    ring
  exact hsize.trans (hpoly n)

end WidthPaper.VII

#print axioms WidthPaper.VII.uniform_tableau_sat
#print axioms WidthPaper.VII.tableau_size_bound

