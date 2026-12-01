import ScheduleTriangleEvent
import ScheduleBroadcastOrder

set_option autoImplicit false

namespace WidthPaper.ReductionComplete.Normalize

open ReadTwo FinalHard.Blocks StackWire FinalTail

abbrev realizedEvent := firstBanks 86 12
abbrev eventBroadcast := nextBanks 86 12

private def bagPulls : List (BankPull 86 12 9) :=
  [⟨eventOutput 4,3,by decide⟩,⟨eventOutput 8,6,by decide⟩]

def broadcastEventBag (middle : Bool) : Block 100 :=
  (pullPlan (9 : Bank 12) bagPulls).seq (liftBlock eventBroadcast (broadcastBagBlock middle))

theorem broadcastEventBag_runs (s : Store 86) (middle : Bool) (bag lhs rhs : List Nat)
    (out : Word) (count : s (eventOutput 4) = marks bag.length)
    (tape : s (eventOutput 8) = (vertexRecords bag).reverse)
    (same : lhs.length = rhs.length) :
    let l := (vertexRecords lhs).reverse
    let r := (vertexRecords rhs).reverse
    let k := lhs.length
    let b := if middle then lhs++bag++rhs else bag++lhs++rhs
    ∃ t ≤ 14*bag.length+12*(vertexRecords bag).length+16*k+6*(l.length+r.length)+21,
      (broadcastEventBag middle).Run (twoStores s (broadcastBagStore [] l r 0 k out)) t
        (twoStores s (broadcastBagStore (vertexRecords bag).reverse l r bag.length k
          ((bagRecord b).reverse++out))) := by
  dsimp only
  let l := (vertexRecords lhs).reverse
  let r := (vertexRecords rhs).reverse
  let a := (vertexRecords bag).reverse
  let k := lhs.length
  let z := broadcastBagStore [] l r 0 k out
  let q := broadcastBagStore a l r bag.length k out
  have A := pullPlan_runs (9 : Bank 12) bagPulls s z rfl
  have fmt : pulledStore bagPulls s z = q := by
    simp only [pulledStore,bagPulls,List.foldl_cons,List.foldl_nil,count,tape,
      show z 3 = [] from rfl,show put z 3 (marks bag.length) 6 = [] from rfl,List.append_nil]
    funext j
    fin_cases j <;> rfl
  have time : pullPlanTime bagPulls s = 6*(bag.length+(vertexRecords bag).length)+5 := by
    simp only [pullPlanTime,bagPulls,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,count,tape,
      marks_len,List.length_reverse]
    omega
  rw [fmt,time] at A
  have B := lift_next_run s (broadcastBagBlock_runs middle bag lhs rhs out same)
  refine ⟨_,?_,Block.seq_run A B⟩
  simp only [List.length_reverse]
  omega

/-- Rewrite the bag stream to the crown emitter's canonical order under
the actual interval and strict-order hypotheses for the local bag. -/
theorem broadcastEventBag_ordered_runs (s : Store 86) (middle : Bool) (bag : List Nat)
    (start len finish : Nat) (out : Word) (count : s (eventOutput 4) = marks bag.length)
    (tape : s (eventOutput 8) = (vertexRecords bag).reverse)
    (sorted : bag.Pairwise (· < ·)) (levels : start+len ≤ finish)
    (positions : ∀ x ∈ bag, if middle then start+len ≤ x ∧ x < finish else x < start) :
    let lhs := ids start len
    let rhs := ids finish len
    let l := (vertexRecords lhs).reverse
    let r := (vertexRecords rhs).reverse
    let b := (bag++(lhs++rhs)).eraseDups.mergeSort (· ≤ ·)
    ∃ t ≤ 14*bag.length+12*(vertexRecords bag).length+16*len+6*(l.length+r.length)+21,
      (broadcastEventBag middle).Run (twoStores s (broadcastBagStore [] l r 0 len out)) t
        (twoStores s (broadcastBagStore (vertexRecords bag).reverse l r bag.length len
          ((bagRecord b).reverse++out))) := by
  dsimp only
  rw [broadcastOrder_exact start len finish bag middle sorted levels positions]
  simpa only [ids_length] using
    broadcastEventBag_runs s middle bag (ids start len) (ids finish len) out count tape (by simp)

#print axioms broadcastEventBag_runs
#print axioms broadcastEventBag_ordered_runs

end WidthPaper.ReductionComplete.Normalize

