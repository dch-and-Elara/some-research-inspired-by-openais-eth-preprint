import AddressCostPoly
import AddressCompleteFromSource

set_option autoImplicit false

namespace WidthPaper.ReductionComplete.Normalize

theorem paddedAddressCost_poly : StepPolynomial paddedAddressCost := by
  let h := addressRowsCost_poly
  let c := StepPolynomial.constant
  let x := h.add (c 1)
  exact (h.add (c 1)).add (((c 100).mul x).mul x)

theorem paddedAddressMachine_uniform :
    ∃ C k : Nat, ∀ s : SAT3, ∃ t ≤ C*(s.word.length+1)^k,
      paddedAddressMachine.Runs (paddedAddressMachine.initial s.word) t (paddedAddressWord s) := by
  obtain ⟨C,k,bound⟩ := paddedAddressCost_poly
  refine ⟨C,k,?_⟩
  intro s
  obtain ⟨t,ht,h⟩ := paddedAddressMachine_runs s
  exact ⟨t,ht.trans (bound _),h⟩

#print axioms paddedAddressMachine_uniform

end WidthPaper.ReductionComplete.Normalize

