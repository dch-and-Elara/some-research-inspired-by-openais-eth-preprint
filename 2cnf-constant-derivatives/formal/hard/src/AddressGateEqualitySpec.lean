import AddressGateEquality
import AddressGateWalkSpec

set_option autoImplicit false

namespace WidthPaper.ReductionComplete.Normalize

open ReadTwo CNFCompiler CNFTrace

theorem addressEqualityOutput_exact {I : Type} {k : Nat} (number : I → Nat)
    (inputs : Nat) (pin : Fin k → I) (j : Fin (2^k)) (base : Nat)
    (numbered : consecutivePins number pin (List.finRange k) base) (old : Table I) :
    let f := Emitter.registerNumber number inputs
    let bits := (List.finRange k).map (fun y => j.val.testBit y.val)
    let expected := addressEqualityOutput bits base (inputs+old.length)
    let actual := (addressEq pin j).run old
    actual.2.map (Emitter.numberGate f) =
        old.map (Emitter.numberGate f)++expected.1 ∧
      inputs+actual.2.length = expected.2.1 ∧ f actual.1 = expected.2.2 := by
  let f := Emitter.registerNumber number inputs
  let mid : Table I := old++[Gate.const true]
  have spec := addressWalkOutput_exact number inputs pin j (List.finRange k) base numbered mid (.inr old.length)
  have begin : (addressEq pin j).run old =
      (addressAnd pin j (List.finRange k) (.inr old.length)).run mid := rfl
  dsimp only at spec ⊢
  rw [begin]
  simpa only [mid,f,addressEqualityOutput,Emitter.registerNumber,Emitter.numberGate,List.length_append,
      List.length_singleton,Nat.add_assoc,List.map_append,List.map_cons,List.map_nil,List.append_assoc,
      List.singleton_append] using spec

#print axioms addressEqualityOutput_exact

end WidthPaper.ReductionComplete.Normalize

