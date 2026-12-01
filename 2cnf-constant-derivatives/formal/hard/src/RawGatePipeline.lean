import RawRelativeWriter
namespace WidthPaper.FinalHard.RawTableau
open WidthPaper.VII WidthPaper.Emitter WidthPaper.ReductionComplete.Normalize
open Paper7.ReductionLanguages (PolyBound Verifier)
set_option autoImplicit false

def tableauWidth (C d : Nat) (x : Word) := (known x).length + width C d x

def rawGatePacket (V : Verifier) (C d : Nat) (x : Word) : Word :=
  preludeWord C d x ++ GateSeed.rawFile V (tableauWidth C d x)

def rawToGates (V : Verifier) (C d : Nat) : Program :=
  .then (.primitive (prelude C d).machine)
    (.primitive (GateSeed.runPrinter (GateSeed.gateWriter V) GateSeed.symbolBits).machine)

theorem rawToGates_runs (V : Verifier) (C d : Nat) :
    ∃ E, (rawToGates V C d).Computes (rawGatePacket V C d) (fun x => (x.length+2)^E) := by
  obtain ⟨A,q,fee⟩ := (GateSeed.gateWriter V).fee.polynomial
  let cost := preludeTime C d
  have small : PolyBound cost := prelude_poly C d
  have one := small.add (PolyBound.constant 1)
  have term := (PolyBound.constant A).mul (one.pow q)
  have cap := one.add ((((PolyBound.constant 6).mul small).add
    ((PolyBound.constant 4).mul ((PolyBound.constant 39).mul term))).add (PolyBound.constant 5))
  obtain ⟨E,he⟩ := poly_to_pow cap
  refine ⟨E,fun x => ?_⟩
  let n := tableauWidth C d x
  let u := preludeWord C d x
  have pre := prelude_runs C d x
  have len : u.length=n+1 := prelude_length C d x
  obtain ⟨t,ht,gt⟩ := GateSeed.gateFile_runs V u n len
  have hlen : u.length ≤ cost x.length := pre.output_length_le
  have hn : n ≤ cost x.length := by omega
  have upper := (fee n).trans (Nat.mul_le_mul_left A (Nat.pow_le_pow_left
    (Nat.add_le_add_right hn 1) q))
  refine ⟨_,?_,Program.Runs.then pre gt⟩
  apply le_trans _ (he x.length)
  change cost x.length+1+t ≤ cost x.length+1+
    (6*cost x.length+4*(39*(A*(cost x.length+1)^q))+5)
  omega

/-- This field-conversion suffix receives the actual fixed-width binary gate
file together with its input pin prefix; no gate generator is presumed. -/
def FileToFields : Prop := ∀ (V : Verifier) (C d : Nat),
  ∃ (p : Program) (E : Nat), ∀ x, ∃ t ≤ ((rawGatePacket V C d x).length+2)^E,
    p.Runs (rawGatePacket V C d x) t (fieldsWire (canonicalSATFields (preparedFormula V C d x)))

theorem of_fileToFields (suffix : FileToFields) : CanonicalSATFieldHard := by
  intro L np
  obtain ⟨V,C,d,rep⟩ := originalNP_preparedFormula np
  obtain ⟨p,E,run⟩ := suffix V C d
  obtain ⟨k,go⟩ := rawToGates_runs V C d
  have base := PolyBound.identity.add (PolyBound.constant 2)
  have a := base.pow k
  have b := (a.add (PolyBound.constant 2)).pow E
  obtain ⟨D,cap⟩ := poly_to_pow ((a.add (PolyBound.constant 1)).add b)
  refine ⟨preparedFormula V C d,.then (rawToGates V C d) p,D,?_,rep⟩
  intro x
  obtain ⟨t,ht,ex⟩ := go x
  obtain ⟨s,hs,es⟩ := run x
  have length := ex.output_length_le.trans ht
  refine ⟨t+1+s,?_,.then ex es⟩
  apply le_trans _ (cap x.length)
  change t+1+s ≤ (x.length+2)^k+1+((x.length+2)^k+2)^E
  exact Nat.add_le_add (Nat.add_le_add_right ht 1) (hs.trans (Nat.pow_le_pow_left
    (Nat.add_le_add_right length 2) E))

end WidthPaper.FinalHard.RawTableau
#print axioms WidthPaper.FinalHard.RawTableau.rawToGates_runs
#print axioms WidthPaper.FinalHard.RawTableau.of_fileToFields
