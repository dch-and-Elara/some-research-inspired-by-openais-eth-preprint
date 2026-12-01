import RawTableauFamily
namespace WidthPaper.FinalHard.RawTableau
open WidthPaper.VII WidthPaper.Emitter WidthPaper.ReductionComplete.Normalize
open Paper7.ReductionLanguages (PolyBound)
set_option autoImplicit false

theorem poly_to_pow {time : Nat → Nat} (h : PolyBound time) :
    ∃ D : Nat, ∀ n, time n ≤ (n+2)^D := by
  obtain ⟨C,e,cap⟩ := h
  refine ⟨C+e,fun n => (cap n).trans ?_⟩
  rw [pow_add]
  exact Nat.mul_le_mul ((Nat.le_of_lt (Nat.lt_two_pow_self : C < 2^C)).trans
    (Nat.pow_le_pow_left (by omega) C)) (Nat.pow_le_pow_left (by omega) e)

/-- A concrete remaining expansion run on the prepared word may be composed
with the raw-word machine without postulating any semantic preprocessing. -/
theorem of_preparedExpansion (expand : PreparedExpansion) : CanonicalSATFieldHard := by
  intro L h
  obtain ⟨V,C,d,rep⟩ := originalNP_preparedFormula h
  obtain ⟨p,B,e,hr⟩ := expand V C d
  let cost := preludeTime C d
  have b : PolyBound cost := prelude_poly C d
  have a := b.add (PolyBound.constant 1)
  have full := a.add ((PolyBound.constant B).mul (a.pow e))
  obtain ⟨D,cap⟩ := poly_to_pow full
  refine ⟨preparedFormula V C d,.then (.primitive (prelude C d).machine) p,D,?_,rep⟩
  intro x
  obtain ⟨t,ht,ex⟩ := hr x
  have pre := prelude_runs C d x
  have small := pre.output_length_le
  refine ⟨_,?_,.then pre ex⟩
  apply le_trans _ (cap x.length)
  change cost x.length+1+t ≤ cost x.length+1+B*(cost x.length+1)^e
  exact Nat.add_le_add_left (ht.trans (Nat.mul_le_mul_left B (Nat.pow_le_pow_left
    (Nat.add_le_add_right small 1) e))) _

end WidthPaper.FinalHard.RawTableau
#print axioms WidthPaper.FinalHard.RawTableau.of_preparedExpansion
