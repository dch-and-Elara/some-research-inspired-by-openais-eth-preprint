import RawTableauPrelude
import CanonicalMeasuredWidth

namespace WidthPaper.FinalHard.RawTableau
open WidthPaper.VII WidthPaper.Emitter WidthPaper.ReductionComplete.Normalize
open Paper7.ReductionLanguages (Input Verifier)
set_option autoImplicit false

private theorem inputWord_injective : Function.Injective inputWord := by
  rintro ⟨n,f⟩ ⟨m,g⟩ he
  change List.ofFn f = List.ofFn g at he
  have hn : n=m := by simpa only [List.length_ofFn] using congrArg List.length he
  subst m
  have hfg : f=g := List.ofFn_injective he
  subst g
  rfl

def extend (x : Word) {w : Nat} (bits : Fin w → Bool) : Input :=
  ⟨(known x).length+w,Fin.append (known x).get bits⟩

theorem extend_eq_pair (x : Word) {w : Nat} (bits : Fin w → Bool) :
    extend x bits = Paper7.ReductionLanguages.pair (toSizedBits x) bits := by
  apply inputWord_injective
  rw [inputWord_pair]
  change List.ofFn (Fin.append (known x).get bits) = pairWord (List.ofFn x.get) (List.ofFn bits)
  rw [List.ofFn_fin_append,List.ofFn_get,List.ofFn_get,known_append]

def preparedFormula (V : Verifier) (C d : Nat) (x : Word) : SAT3 :=
  verifierTableauWord V (known x) (width C d x)

theorem preparedFormula_iff (V : Verifier) (C d : Nat) (x : Word) :
    (preparedFormula V C d x).yes ↔ ∃ bits : Fin (width C d x) → Bool,
      Paper7.ReductionLanguages.Accepts V.decider (Paper7.ReductionLanguages.pair (toSizedBits x) bits) := by
  rw [←sat3_language_encoded,preparedFormula,verifierTableauWord_iff]
  apply exists_congr; intro bits
  change Paper7.ReductionLanguages.Accepts V.decider (extend x bits) ↔ _
  rw [extend_eq_pair]

theorem originalNP_preparedFormula {L : Word → Prop} (np : NP L) :
    ∃ (V : Verifier) (C d : Nat), ∀ x : Word, L x ↔ (preparedFormula V C d x).yes := by
  obtain ⟨V,C,d,hV⟩ := original_np_to_paper7 np
  refine ⟨V,C,d,fun x => ?_⟩
  rw [preparedFormula_iff]
  have h := hV (toSizedBits x)
  change L (List.ofFn x.get) ↔ _ at h
  rwa [List.ofFn_get] at h

/-- Only the as-yet unimplemented tableau expansion on the self-delimiting
physical prelude remains in this interface. Its run may not be replaced
by an oracle about the sizes or semantics of the typed formula. -/
def PreparedExpansion : Prop := ∀ (V : Verifier) (C d : Nat),
  ∃ (p : Program) (B e : Nat), ∀ x : Word, ∃ t ≤ B*((preludeWord C d x).length+1)^e,
    p.Runs (preludeWord C d x) t (fieldsWire (canonicalSATFields (preparedFormula V C d x)))

end WidthPaper.FinalHard.RawTableau

#print axioms WidthPaper.FinalHard.RawTableau.extend_eq_pair
#print axioms WidthPaper.FinalHard.RawTableau.preparedFormula_iff
#print axioms WidthPaper.FinalHard.RawTableau.originalNP_preparedFormula
