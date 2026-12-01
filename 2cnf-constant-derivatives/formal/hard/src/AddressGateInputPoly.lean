import AddressCostPoly
import AddressGateInput

set_option autoImplicit false

namespace WidthPaper.ReductionComplete.Normalize

open FinalHard.Blocks StackWire

def gateInputEnvelope (L : Nat) : Nat :=
  13*addressRowsCost L+196*L+300+padAddressCost (addressRowsCost L)

theorem gateInput_envelope (L : Nat) : gateInputCost L ≤ gateInputEnvelope L := by
  have one : rankSourceCost L ≤ localNormalizeCost L := by
    unfold localNormalizeCost
    omega
  have two : localNormalizeCost L ≤ addressRowsCost L := by
    dsimp only [addressRowsCost]
    omega
  have seed : gateSeedCost L ≤ 6*rankSourceCost L+90*L+116 := by
    unfold gateSeedCost rankSourceCost
    omega
  dsimp only [gateInputEnvelope,gateInputCost,addressFrontierCost,addressSeedCost]
  omega

theorem gateInputEnvelope_poly : StepPolynomial gateInputEnvelope := by
  let h := addressRowsCost_poly
  let c := StepPolynomial.constant
  let x := h.add (c 1)
  have pad := ((c 100).mul x).mul x
  exact ((((c 13).mul h).add ((c 196).mul StepPolynomial.identity)).add (c 300)).add pad

theorem gateInputFromSource_uniform :
    ∃ C e : Nat, ∀ (s : SAT3) (zero : Bool), ∃ t ≤ C*(s.word.length+1)^e, ∃ pre,
      (gateInputFromSource zero).Run ((gateInputFromSource zero).machine.initial s.word).stack t
        (twoStores pre (seededRegisterStore (CanonicalTrace.source s).n
          (CNFTrace.addressWidth (CanonicalTrace.source s)) zero)) ∧
      pre (frontierRows zero) = paddedAddressWord s := by
  obtain ⟨C,e,cap⟩ := gateInputEnvelope_poly
  refine ⟨C,e,?_⟩
  intro s zero
  obtain ⟨t,ht,pre,run,out⟩ := gateInputFromSource_runs s zero
  exact ⟨t,ht.trans ((gateInput_envelope _).trans (cap _)),pre,run,out⟩

#print axioms gateInputFromSource_uniform

end WidthPaper.ReductionComplete.Normalize

