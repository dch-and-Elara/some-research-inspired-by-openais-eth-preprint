import ScheduleRegularBagLoop
import SchedulePayloadBags

set_option autoImplicit false

namespace WidthPaper.ReductionComplete.Normalize

open ReadTwo FinalHard.Blocks StackWire FinalTail

open private WidthPaper.ReductionComplete.Normalize.pairBags
  WidthPaper.ReductionComplete.Normalize.pathBags_succ from SchedulePayloadBags

private abbrev bagRegs := firstBanks 100 2
private abbrev fuel := nextBanks 100 2

def singleRegularSection (middle : Bool) : Block 104 :=
  Block.test (nonempty (fuel 0))
    ((liftBlock bagRegs (regularBagBlock false middle)).seq
      ((liftBlock fuel (changeOne 0 .pop)).seq (regularBagLoop true middle))) Block.skip

private theorem decrementFuel_runs (n : Nat) :
    (changeOne (0 : Bank 2) .pop).Run (regularFuelStore (n+1)) 2 (regularFuelStore n) := by
  let s := regularFuelStore (n+1)
  have A := changeOne_run (0 : Bank 2) .pop s
  have f : put s 0 (StackOp.apply .pop (s 0)) = regularFuelStore n := by
    funext j
    fin_cases j <;> rfl
  rwa [f] at A

def bandRows (middle : Bool) (l r : List Nat) (bs : List (List Nat)) : List (List Nat) :=
  bs.map fun b => if middle then l++b++r else b++l++r

private theorem consecutivePairs (a n : Nat) :
    (ids a n).map (localPathBag true) = WidthPaper.ReductionComplete.Normalize.pairBags n a := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    have h : ids a (n+1) = a::ids (a+1) n := by
      simp only [ids,List.range_succ_eq_map,List.map_cons,List.map_map,Nat.add_zero]
      congr 1
      apply List.map_congr_left
      intro i _
      change a+(i+1) = a+1+i
      omega
    rw [h,List.map_cons,ih]
    rfl

private theorem pairRows (middle : Bool) (a n : Nat) (l r : List Nat) :
    regularRows true middle a n l r =
      bandRows middle l r (WidthPaper.ReductionComplete.Normalize.pairBags n a) := by
  rw [← consecutivePairs]
  simp only [regularRows,bandRows,List.map_map,Function.comp_def]

/-- Emit the initial singleton and the subsequent pairs of a physical
path decomposition, broadcasting the two crowns as each bag is written. -/
theorem singleRegularSection_runs (middle : Bool) (a n M : Nat) (l r : List Nat) (out : Word)
    (fit : a+n ≤ M) (same : l.length = r.length) :
    ∃ t ≤ regularRowBudget M l r*n+2,
      (singleRegularSection middle).Run (twoStores (regularBagFrame a l r out) (regularFuelStore n)) t
        (twoStores (regularBagFrame (a+(n-1)) l r ((bagTable (bandRows middle l r (pathBags a n))).reverse++out))
          (regularFuelStore 0)) := by
  cases n with
  | zero =>
    have off : nonempty (fuel 0) (tops (twoStores (regularBagFrame a l r out) (regularFuelStore 0))) = false := rfl
    have A := Block.test_no (yes := (liftBlock bagRegs (regularBagBlock false middle)).seq
      ((liftBlock fuel (changeOne 0 .pop)).seq (regularBagLoop true middle))) off (Block.skip_run _)
    exact ⟨2,by simp, A⟩
  | succ n =>
    let row := if middle then l++[a]++r else [a]++l++r
    let next := (bagRecord row).reverse++out
    let start := twoStores (regularBagFrame a l r out) (regularFuelStore (n+1))
    obtain ⟨u,hu,A⟩ := regularBagBlock_runs false middle a l r out same
    have A' : (regularBagBlock false middle).Run (regularBagFrame a l r out) u (regularBagFrame a l r next) := A
    obtain ⟨v,hv,B⟩ := regularBagLoop_runs true middle a n M l r next (by omega) same
    rw [pairRows] at B
    have on : nonempty (fuel 0) (tops start) = true := rfl
    have run := Block.test_yes (no := Block.skip) on (Block.seq_run (lift_first_run (regularFuelStore (n+1)) A')
      (Block.seq_run (lift_next_run (regularBagFrame a l r next) (decrementFuel_runs n)) B))
    rw [WidthPaper.ReductionComplete.Normalize.pathBags_succ]
    refine ⟨u+(2+v)+1,?_,?_⟩
    · rw [Nat.mul_succ]
      have cap : u+2 ≤ regularRowBudget M l r := by unfold regularRowBudget; omega
      omega
    · simpa only [singleRegularSection,start,bandRows,List.map_cons,Nat.succ_sub_one,bagTable,
        List.flatMap_cons,List.reverse_append,List.append_assoc,row,next] using run

theorem markerRows_exact (middle : Bool) (a n : Nat) (l r : List Nat) :
    regularRows false middle a n l r = bandRows middle l r ((ids a n).map fun j => [j]) := by
  simp only [regularRows,bandRows,List.map_map,Function.comp_def,localPathBag,Bool.false_eq_true,if_false]

theorem bandRows_exact (middle : Bool) (bs : List (List Nat)) (start len finish : Nat)
    (sorted : ∀ b ∈ bs, b.Pairwise (· < ·)) (levels : start+len ≤ finish)
    (positions : ∀ b ∈ bs, ∀ v ∈ b, if middle then start+len ≤ v ∧ v < finish else v < start) :
    bandRows middle (ids start len) (ids finish len) bs = broadcast (ids start len++ids finish len) bs := by
  unfold bandRows broadcast
  apply List.map_congr_left
  intro b hb
  exact (broadcastOrder_exact start len finish b middle (sorted b hb) levels (positions b hb)).symm

#print axioms singleRegularSection_runs
#print axioms bandRows_exact

end WidthPaper.ReductionComplete.Normalize

