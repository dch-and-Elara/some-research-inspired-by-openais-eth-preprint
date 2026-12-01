import ScheduleTriangleTableStep
import AddressPolyBound

set_option autoImplicit false

namespace WidthPaper.ReductionComplete.Normalize

open ReadTwo FinalHard.Blocks StackWire FinalTail

def triangleTableLoop : Block 114 :=
  Block.loop (nonempty (tableControl 0)) triangleTableStep

def triangleBroadcastBags (F : Emitter.RawCNF) (w t left : Nat) (lhs rhs : List Nat) : List (List Nat) :=
  (ids t left).map fun k => numericTriangleBag w k F++lhs++rhs

private theorem triangleBroadcastBags_next (F : Emitter.RawCNF) (w t left : Nat) (lhs rhs : List Nat) :
    triangleBroadcastBags F w t (left+1) lhs rhs =
      (numericTriangleBag w t F++lhs++rhs)::triangleBroadcastBags F w (t+1) left lhs rhs := by
  have h : ids t (left+1) = t::ids (t+1) left := by
    simp only [ids,List.range_succ_eq_map,List.map_cons,List.map_map,Nat.add_zero]
    congr 1
    apply List.map_congr_left
    intro i _
    change t+(i+1) = t+1+i
    omega
  rw [triangleBroadcastBags,h,List.map_cons]
  rfl

def triangleTableBudget (M : Nat) : Nat := (triangleTableStepBudget M+1)*M+1

/-- Execute the real event loop, reusing the original truth-row tape on
each event and accumulating the complete broadcast triangle section. -/
theorem triangleTableLoop_runs (F : Emitter.RawCNF) (w left t M : Nat)
    (lhs rhs : List Nat) (out : Word) (short : ∀ row ∈ F, row.length ≤ 3)
    (bounded : ∀ row ∈ F, ∀ p ∈ row, p.1 ≤ M) (same : lhs.length = rhs.length)
    (h : TriangleTableBounds F w M lhs rhs) (events : t+left ≤ M) :
    ∃ u ≤ (triangleTableStepBudget M+1)*left+1,
      triangleTableLoop.Run
        (twoStores (triangleTableStore F w left t lhs rhs out) (fun _ : Bank 100 => [])) u
        (twoStores (triangleTableStore F w 0 (t+left) lhs rhs
          ((bagTable (triangleBroadcastBags F w t left lhs rhs)).reverse++out)) (fun _ : Bank 100 => [])) := by
  induction left generalizing t out with
  | zero =>
    have off : nonempty (tableControl 0)
        (tops (twoStores (triangleTableStore F w 0 t lhs rhs out) (fun _ : Bank 100 => []))) = false := rfl
    simp only [Nat.mul_zero,Nat.zero_add,Nat.add_zero,show triangleBroadcastBags F w t 0 lhs rhs = [] from rfl,
      show bagTable [] = [] from rfl,List.reverse_nil,List.nil_append]
    exact ⟨1,le_rfl,Block.loop_done off⟩
  | succ left ih =>
    let b := numericTriangleBag w t F++lhs++rhs
    obtain ⟨u,hu,A⟩ := triangleTableStep_runs F w left t M lhs rhs out short bounded same h (by omega)
    obtain ⟨v,hv,B⟩ := ih (t+1) ((bagRecord b).reverse++out) (by omega)
    have on : nonempty (tableControl 0)
        (tops (twoStores (triangleTableStore F w (left+1) t lhs rhs out) (fun _ : Bank 100 => []))) = true := rfl
    have run := Block.loop_step on A B
    rw [show t+1+left = t+(left+1) by omega] at run
    refine ⟨u+v+1,?_,?_⟩
    · rw [Nat.mul_succ]
      omega
    · rw [triangleBroadcastBags_next]
      simpa only [triangleTableLoop,bagTable,List.flatMap_cons,List.reverse_append,List.append_assoc,b] using run

theorem triangleTableBudget_poly {f : Nat → Nat} (h : StepPolynomial f) :
    StepPolynomial (fun L => triangleTableBudget (f L)) := by
  let c := StepPolynomial.constant
  let mul {g : Nat → Nat} (n : Nat) (hp : StepPolynomial g) := (c n).mul hp
  let V := (((mul 18 h).add (c 15)).mul h)
  let small := (((((mul 15 h).add (mul 123 h)).add (mul 22 h)).add (mul 6 (h.add V))).add
    (mul 2 ((((mul 72 h).add (c 328)).mul h).add (c 6)))).add (c 133)
  let cycle := (((mul 200 small).add (mul 6 V)).add (c 80))
  let event := (((mul 13 ((cycle.mul h).add (c 1))).add (mul 99 (h.add h))).add (mul 2 h)).add (c 89)
  let step := (mul 320 (((mul 70 h).add (c 36)).add (mul 27 event))).add (c 120)
  exact (((step.add (c 1)).mul h).add (c 1))

#print axioms triangleTableLoop_runs
#print axioms triangleTableBudget_poly

end WidthPaper.ReductionComplete.Normalize

