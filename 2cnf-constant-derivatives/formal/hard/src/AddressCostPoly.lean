import AddressSortedFromSource
import AddressPolyBound

set_option autoImplicit false

namespace WidthPaper.ReductionComplete.Normalize

private theorem sortStepPolynomial {u m : Nat → Nat} (hu : StepPolynomial u) (hm : StepPolynomial m) :
    StepPolynomial (fun l => sortStepCost (u l) (m l)) := by
  let c := StepPolynomial.constant
  have main := (((c 24).mul hu).add (c 40)).mul (hm.add (c 1))
  have scan := (c 12).mul ((hm.add (c 1)).mul (((c 2).mul hu).add (c 1)))
  exact (((main.add ((c 5).mul hu)).add (c 7)).add scan)

private theorem normalizationPolynomial : StepPolynomial localNormalizeCost := by
  let c := StepPolynomial.constant
  let n := StepPolynomial.identity
  have mass := (((c 24).mul n).mul n).add ((c 6).mul n)
  have onePass := ((((c 9).mul mass).add ((c 31).mul n)).add (c 36))
  have slot : StepPolynomial slotBudget :=
    ((((c 28).mul onePass).add ((c 33).mul n)).add (c 43))
  have sort := ((sortStepPolynomial n n).add (c 1)).mul n
  have pairs := (c 18).mul (n.mul (((c 2).mul n).add (c 1)))
  have unique := (((c 27).mul n).add (c 7)).mul ((c 3).mul n)
  have backfill := (c 4).mul (((((c 700).add ((c 120).mul slot)).add (c 2601)).mul n).add (c 1))
  have source : StepPolynomial rankSourceCost :=
    (((((((c 4069).mul n).add (c 99)).add sort).add pairs).add unique).add ((c 6).mul mass)).add backfill
  have normalize := (c 4).mul (((((c 200).add ((c 1400).mul ((c 3).mul n))).add (c 5601)).mul source).add (c 1))
  exact (((source.add (c 1)).add normalize).add (c 1))

private theorem physicalKeyPolynomial {f : Nat → Nat} (hf : StepPolynomial f) :
    StepPolynomial (fun l => physicalKeyCost (f l)) := by
  let c := StepPolynomial.constant
  have changing := ((((c 1000).mul (hf.add (c 2))).add (c 2301)).mul hf).add (c 1)
  exact ((((c 12).mul hf).add (c 20)).add ((c 4).mul changing))

private theorem sortPolynomial {f : Nat → Nat} (hf : StepPolynomial f) :
    StepPolynomial (fun l => addressSortCost (f l)) := by
  let c := StepPolynomial.constant
  have sort := ((sortStepPolynomial hf hf).add (c 1)).mul hf
  have scan := (c 6).mul (hf.mul (((c 2).mul hf).add (c 1)))
  exact (((sort.add ((c 6).mul hf)).add scan).add (c 5))

theorem addressRowsCost_poly : StepPolynomial addressRowsCost := by
  let h := normalizationPolynomial
  let keys := physicalKeyPolynomial h
  exact (((h.add (StepPolynomial.constant 2)).add keys).add (sortPolynomial keys))

theorem addressRowsMachine_uniform :
    ∃ C k : Nat, ∀ s : SAT3, ∃ t ≤ C*(s.word.length+1)^k,
      addressRowsMachine.Runs (addressRowsMachine.initial s.word) t (canonicalAddressWord s) := by
  obtain ⟨C,k,cap⟩ := addressRowsCost_poly
  refine ⟨C,k,?_⟩
  intro s
  obtain ⟨t,ht,h⟩ := addressRowsMachine_runs s
  exact ⟨t,ht.trans (cap _),h⟩

#print axioms addressRowsCost_poly
#print axioms addressRowsMachine_uniform

end WidthPaper.ReductionComplete.Normalize

