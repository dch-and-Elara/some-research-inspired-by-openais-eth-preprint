import ScheduleRegularBag

set_option autoImplicit false

namespace WidthPaper.ReductionComplete.Normalize

open FinalHard.Blocks StackWire ReadTwo FinalTail

private abbrev bagRegisters := firstBanks 100 2
private abbrev bagFuel := nextBanks 100 2

def regularFuelStore (n : Nat) : Store 2 := fun j => if j = 0 then marks n else []

def advanceRegularVertex : Block 100 :=
  changeOne (realizedEvent (eventOutput 3)) (.push true)

theorem advanceRegularVertex_runs (a : Nat) (l r : List Nat) (out : Word) :
    advanceRegularVertex.Run (regularBagFrame a l r out) 2 (regularBagFrame (a+1) l r out) := by
  let s := regularBagFrame a l r out
  have A := changeOne_run (realizedEvent (eventOutput 3)) (.push true) s
  have v : StackOp.apply (.push true) (s (realizedEvent (eventOutput 3))) = marks (a+1) := rfl
  rw [v] at A
  have f : put (triangleBagFieldStore a 0 []) 3 (marks (a+1)) = triangleBagFieldStore (a+1) 0 [] := by
    funext j
    fin_cases j <;> rfl
  unfold s regularBagFrame realizedEvent eventOutput at A
  simpa only [twoStores_put_first,twoStores_put_next,f] using A

private theorem popFuel_runs (n : Nat) :
    (changeOne (0 : Bank 2) .pop).Run (regularFuelStore (n+1)) 2 (regularFuelStore n) := by
  let s := regularFuelStore (n+1)
  have A := changeOne_run (0 : Bank 2) .pop s
  have f : put s 0 (StackOp.apply .pop (s 0)) = regularFuelStore n := by
    funext j
    fin_cases j <;> rfl
  rwa [f] at A

private def regularBagStep (pair middle : Bool) : Block 104 :=
  (liftBlock bagRegisters (regularBagBlock pair middle)).seq
    ((liftBlock bagRegisters advanceRegularVertex).seq (liftBlock bagFuel (changeOne 0 .pop)))

def regularBagLoop (pair middle : Bool) : Block 104 :=
  Block.loop (nonempty (bagFuel 0)) (regularBagStep pair middle)

def regularRows (pair middle : Bool) (a k : Nat) (l r : List Nat) : List (List Nat) :=
  (ids a k).map fun j =>
    if middle then l++localPathBag pair j++r else localPathBag pair j++l++r

private theorem regularRows_next (pair middle : Bool) (a k : Nat) (l r : List Nat) :
    regularRows pair middle a (k+1) l r =
      (if middle then l++localPathBag pair a++r else localPathBag pair a++l++r)::
        regularRows pair middle (a+1) k l r := by
  have h : ids a (k+1) = a::ids (a+1) k := by
    simp only [ids,List.range_succ_eq_map,List.map_cons,List.map_map,Nat.add_zero]
    congr 1
    apply List.map_congr_left
    intro i _
    change a+(i+1) = a+1+i
    omega
  rw [regularRows,h,List.map_cons]
  rfl

def regularRowBudget (M : Nat) (l r : List Nat) : Nat :=
  100*M+235+16*l.length+6*((vertexRecords l).length+(vertexRecords r).length)

/-- Reuse one machine to write a complete consecutive singleton or
two-vertex bag section with both crown broadcasts. -/
theorem regularBagLoop_runs (pair middle : Bool) (a k M : Nat) (l r : List Nat) (out : Word)
    (fit : a+k ≤ M) (same : l.length = r.length) :
    ∃ t ≤ regularRowBudget M l r*k+1,
      (regularBagLoop pair middle).Run (twoStores (regularBagFrame a l r out) (regularFuelStore k)) t
        (twoStores (regularBagFrame (a+k) l r ((bagTable (regularRows pair middle a k l r)).reverse++out))
          (regularFuelStore 0)) := by
  induction k generalizing a out with
  | zero =>
    have off : nonempty (bagFuel 0) (tops (twoStores (regularBagFrame a l r out) (regularFuelStore 0))) = false := rfl
    simp only [Nat.mul_zero,Nat.zero_add,Nat.add_zero,show regularRows pair middle a 0 l r = [] from rfl,
      show bagTable [] = [] from rfl,List.reverse_nil,List.nil_append]
    exact ⟨1,le_rfl,Block.loop_done off⟩
  | succ k ih =>
    let row := if middle then l++localPathBag pair a++r else localPathBag pair a++l++r
    let next := (bagRecord row).reverse++out
    obtain ⟨u,hu,A⟩ := regularBagBlock_runs pair middle a l r out same
    have B := advanceRegularVertex_runs a l r next
    have AB := Block.seq_run (lift_first_run (regularFuelStore (k+1)) A)
      (Block.seq_run (lift_first_run (regularFuelStore (k+1)) B)
        (lift_next_run (regularBagFrame (a+1) l r next) (popFuel_runs k)))
    obtain ⟨v,hv,C⟩ := ih (a+1) next (by omega)
    have yes : nonempty (bagFuel 0) (tops (twoStores (regularBagFrame a l r out) (regularFuelStore (k+1)))) = true := rfl
    have E := Block.loop_step yes AB C
    rw [show a+1+k = a+(k+1) by omega] at E
    refine ⟨u+(2+2)+v+1,?_,?_⟩
    · rw [Nat.mul_succ]
      have cap : u+5 ≤ regularRowBudget M l r := by unfold regularRowBudget; omega
      omega
    · rw [regularRows_next]
      simpa only [regularBagLoop,regularBagStep,bagTable,List.flatMap_cons,List.reverse_append,
        List.append_assoc,row,next] using E

#print axioms regularBagLoop_runs

end WidthPaper.ReductionComplete.Normalize

