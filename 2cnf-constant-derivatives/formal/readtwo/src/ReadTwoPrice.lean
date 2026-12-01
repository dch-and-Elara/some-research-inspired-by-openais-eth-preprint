import RawReadTwo
import ReadTwoIncrement
import ReadTwoPair

namespace WidthPaper.ReadTwo

open AOracleMachineTime

/-- A reachable DP candidate uses the actual incrementer and the comparator
on the specified self-delimiting pair. The two runs deliberately expose the
intermediate word holding the old price and the new candidate. -/
theorem reachable_price_calls (es : List Event) (key : Key) (price old : Word)
    (delta : Bool) (hreach : (key,bitsValue price) ∈ run es initial)
    (hwidth : es.length+1 ≤ price.length) (hmatch : price.length = old.length) :
    let candidate := Counter.Increment.digits delta price
    let newPrice := bitsValue price + delta.toNat
    (Program.then (.primitive Counter.Increment.first)
      (.primitive Counter.Increment.reverseMachine)).Runs
      (delta :: price) (2*price.length+4) candidate ∧
    (Program.then (.primitive Counter.Pair.pack) (.primitive Counter.machine)).Runs
      (pairWord candidate old) (7*price.length+7) [decide (newPrice < bitsValue old)] ∧
    ((if newPrice < bitsValue old then newPrice else bitsValue old) =
      min (bitsValue old) newPrice) := by
  obtain ⟨hinc,hvalue⟩ := Counter.Increment.reachable_increment es key price delta hreach hwidth
  have hlen := Counter.Increment.digits_length price delta
  have hcmp := Counter.Pair.compare_pairWord (Counter.Increment.digits delta price) old (hlen.trans hmatch)
  dsimp only
  refine ⟨hinc,by rwa [hlen,hvalue] at hcmp,?_⟩
  by_cases hlt : bitsValue price + delta.toNat < bitsValue old
  · rw [if_pos hlt,min_eq_right hlt.le]
  · rw [if_neg hlt,min_eq_left (Nat.le_of_not_gt hlt)]

noncomputable def countCandidates (events : List Event) : Nat :=
  (events.foldl (fun acc e =>
    (compress (expand e acc.1),acc.2+(expand e acc.1).length)) (initial,0)).2

/-- Explicit quadratic envelope for the two actual counter calls only.
Every event prefix uses counters of width events.length + 1. -/
theorem price_call_budget (events : List Event) :
    countCandidates events * (9*(events.length+1)+11) ≤
      (2*(2^(2^8)*2)) * (events.length*(9*events.length+20)) := by
  have h : initial.length ≤ 2^(2^8)*2 := by
    change 1 ≤ 2^(2^8)*2
    exact Nat.mul_pos (Nat.pow_pos (by decide)) (by decide)
  have hc := Counter.charged_candidates events initial h
  change countCandidates events ≤ events.length * (2*(2^(2^8)*2)) at hc
  calc
    _ ≤ (events.length * (2*(2^(2^8)*2))) * (9*(events.length+1)+11) :=
      Nat.mul_le_mul_right _ hc
    _ = _ := by ring

end WidthPaper.ReadTwo

#print axioms WidthPaper.ReadTwo.reachable_price_calls
#print axioms WidthPaper.ReadTwo.price_call_budget
