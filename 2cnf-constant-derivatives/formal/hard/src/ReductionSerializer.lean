import ReductionFamilies
import TailCost

set_option autoImplicit false

namespace WidthPaper.ReductionComplete

open Emitter FinalTail

/-- The length bound is in bits of the original SAT encoding. -/
def positiveWordBudget (input : Word) : Nat :=
  max 204 (wordBound (30*(2000*(input.length+2)^3)+8))

theorem positive_serializes_all (s : SAT3) (z : Bool) :
    ∃ x : PathInstance, checkedEmitter (CanonicalTrace.prune s) z false = some x ∧
      x.word.length ≤ positiveWordBudget s.word ∧
      ∃ steps ≤ 6*positiveWordBudget s.word+2,
        (Program.primitive serializer).Runs (pathWire x) steps x.word := by
  obtain ⟨x,hx,_,_,_,_,_,_⟩ := positive_checked_all s z
  have bound : x.word.length ≤ positiveWordBudget s.word := by
    by_cases h : CNFTrace.live (CanonicalTrace.source s)
    · obtain ⟨y,hy,_,hb,_⟩ := encoded_final_serializer s z h
      have eq : x = y := Option.some.inj ((checked_positive_functional hx).symm.trans hy)
      exact eq.symm ▸ hb.trans (le_max_right ..)
    · obtain ⟨b,hb⟩ := fixed_input_when_not_live s z h
      have eq : x = fixedInstance z b := Option.some.inj
        ((checked_positive_functional hx).symm.trans (functional_from_fixed hb))
      have hn : (fixedInstance z b).word.length ≤ 204 := by
        cases z <;> cases b <;> decide
      exact eq.symm ▸ hn.trans (le_max_left ..)
  obtain ⟨t,ht,run⟩ := path_serializer x
  exact ⟨x,hx,bound,t,by omega,run⟩

#print axioms positive_serializes_all

end WidthPaper.ReductionComplete

