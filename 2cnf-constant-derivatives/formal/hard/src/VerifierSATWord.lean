import NumberedSAT
import Paper7.ReductionPolynomialSize

namespace WidthPaper.FromVerifier
open Paper7 ReductionLanguages WidthPaper.FromCircuit WidthPaper.Emitter

/-- Paper VII's exact ordinary verifier language now reaches the present binary
SAT word, with an actual uniform stack machine for the field-to-word suffix.
Generation of the input fields by a stack program is an additional obligation. -/
theorem uniform_sat_words {L : ReductionLanguages.Language} (h : ReductionLanguages.NP L) :
    ∃ family : ReductionLanguages.Input → SAT3, ∃ C d : Nat, ∀ x,
      (L x ↔ SAT3Language (family x).word) ∧
      (family x).word.length ≤ C*(x.1+1)^d ∧
      ∃ t ≤ C*(x.1+1)^d,
        (WidthPaper.Program.primitive serializer).Runs
          (fieldsWire (satFields (family x))) t (family x).word := by
  obtain ⟨v,c,d,a,b,available⟩ := np_polynomial_formula h
  exact uniform_numbered (fun x : ReductionLanguages.Input => x.1) L
    (fun x => c*(x.1+1)^d + (v.block x (c*(x.1+1)^d)).gates)
    (fun x => v.numberedFormula x (c*(x.1+1)^d)) a b available

#print axioms uniform_sat_words
end WidthPaper.FromVerifier
