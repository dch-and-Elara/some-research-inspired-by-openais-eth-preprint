import BinarySAT
import Mathlib.Logic.Equiv.Fin.Basic
import Paper7.CircuitEncodingCNF

namespace WidthPaper.VII

open Paper7

def renameLiteral {w g : Nat} (l : DefinitionalCNF.Literal (Fin w ⊕ Fin g)) :
    WidthPaper.Literal (w+g) := ⟨finSumFinEquiv l.1,l.2⟩

/-- Keep the ordered list of clauses and all literal occurrences emitted by
Paper VII. Only wire names are relabelled. -/
def satInstance {w : Nat} (c : CircuitEncoding.Circuit (Fin w)) : SAT3 :=
  ⟨w+c.gates,(CircuitEncoding.formula c).map (List.map renameLiteral),by
    intro d hd
    obtain ⟨old,ho,rfl⟩ := List.mem_map.mp hd
    simpa using (CircuitEncoding.formula_size c).2.2 old ho⟩

theorem clause_size {w : Nat} (c : CircuitEncoding.Circuit (Fin w)) :
    (satInstance c).clauses.length ≤ 4*c.gates+1 := by
  simpa [satInstance] using (CircuitEncoding.formula_size c).2.1

private theorem lit_eval {w g : Nat} (a : Fin (w+g) → Bool)
    (l : DefinitionalCNF.Literal (Fin w ⊕ Fin g)) :
    (renameLiteral l).eval a = DefinitionalCNF.literalValue (a ∘ finSumFinEquiv) l := by
  rcases l with ⟨v,b⟩
  cases b <;> cases hv : a (finSumFinEquiv v) <;>
    simp [renameLiteral,Literal.eval,DefinitionalCNF.literalValue,hv]

theorem satInstance_iff_holds {w : Nat} (c : CircuitEncoding.Circuit (Fin w)) :
    (satInstance c).yes ↔ ∃ a, DefinitionalCNF.Holds (CircuitEncoding.formula c) a := by
  constructor
  · rintro ⟨a,ha⟩
    refine ⟨a ∘ finSumFinEquiv,fun d hd => ?_⟩
    obtain ⟨l,hl,ht⟩ := ha _ (List.mem_map.mpr ⟨d,hd,rfl⟩)
    obtain ⟨l',hl',rfl⟩ := List.mem_map.mp hl
    exact List.any_eq_true.mpr ⟨l',hl', (lit_eval a l').symm.trans ht⟩
  · rintro ⟨a,ha⟩
    refine ⟨a ∘ finSumFinEquiv.symm, fun d hd => ?_⟩
    obtain ⟨old,ho,rfl⟩ := List.mem_map.mp hd
    obtain ⟨l,hl,ht⟩ := List.any_eq_true.mp (ha old ho)
    refine ⟨renameLiteral l,List.mem_map.mpr ⟨l,hl,rfl⟩,?_⟩
    rw [lit_eval]
    have he : (a ∘ finSumFinEquiv.symm) ∘ finSumFinEquiv = a := by
      funext i
      simp
    rwa [he]

/-- The specified binary SAT language recognizes the actual Paper VII CNF
of a circuit if and only if a primary assignment makes its output true. -/
theorem sat_word_iff {w : Nat} (c : CircuitEncoding.Circuit (Fin w)) :
    SAT3Language (satInstance c).word ↔ ∃ a : Fin w → Bool, c.eval a = true := by
  rw [sat3_language_encoded,satInstance_iff_holds]
  let e := CircuitEncoding.solutionEquiv c
  constructor
  · rintro ⟨a,h⟩
    exact ⟨(e ⟨a,h⟩).val,(e ⟨a,h⟩).property⟩
  · rintro ⟨a,h⟩
    exact ⟨(e.symm ⟨a,h⟩).val,(e.symm ⟨a,h⟩).property⟩

end WidthPaper.VII

#print axioms WidthPaper.VII.sat_word_iff
#print axioms WidthPaper.VII.clause_size
