import Paper7ProgramTape
import VerifierSATWord

namespace WidthPaper.FinalHard

open WidthPaper.VII
open Paper7.ReductionLanguages (Input)

set_option autoImplicit false

/-- Once a concrete terminating verifier is built, its exact-width
witness convention and the VII formula interface share the raw pair encoding. -/
theorem padded_verifier_np {L : Word → Prop} (p : Program) (C d : Nat)
    (hlang : ∀ x, L x ↔
      ∃ w, w.length ≤ witnessCapacity C d x ∧
        ∃ t ≤ C*((pairWord x w).length+2)^d,p.Runs (pairWord x w) t [true])
    (V : Paper7.ReductionLanguages.Verifier)
    (haccept : ∀ x : Input,
      ∀ bits : Fin (importedWitnessWidth C d x.1) → Bool,
      Paper7.ReductionLanguages.Accepts V.decider (Paper7.ReductionLanguages.pair x bits) ↔
        ∃ hb : (inputWord x).length = x.1,
          verifyFixed p C d (inputWord x)
            (fun i => bits (Fin.cast (congrArg (importedWitnessWidth C d) hb) i)) = true) :
    Paper7.ReductionLanguages.NP (fun x => L (inputWord x)) := by
  refine ⟨V,C*2^d+1,d,fun x => ?_⟩
  dsimp only
  have hw : (inputWord x).length = x.1 := List.length_ofFn
  rw [hlang,← verifyFixed_iff]
  refine ⟨?_,?_⟩
  · rintro ⟨bits,hb⟩
    let b : Fin (importedWitnessWidth C d x.1) → Bool :=
      fun i => bits (Fin.cast (congrArg (importedWitnessWidth C d) hw.symm) i)
    refine ⟨b,(haccept x b).mpr ⟨hw,?_⟩⟩
    have he : (fun i => b (Fin.cast (congrArg (importedWitnessWidth C d) hw) i)) = bits := by
      funext i
      simp [b]
    rwa [he]
  · rintro ⟨bits,hb⟩
    obtain ⟨_,h⟩ := (haccept x bits).mp hb
    exact ⟨_,h⟩

end WidthPaper.FinalHard

#print axioms WidthPaper.FinalHard.padded_verifier_np

