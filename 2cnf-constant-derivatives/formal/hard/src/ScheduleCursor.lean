import ScheduleInvocation

set_option autoImplicit false

namespace WidthPaper.ReductionComplete.Normalize

open ReadTwo CNFCompiler CNFTrace FinalHard.Blocks StackWire

private def shiftCursor (op2 : Bool) (_ : Tops 18) (j : Bank 18) : StackOp :=
  if j = 4 ∨ j = 5 then .push true
  else if op2 then .keep
  else if j = 3 then .push true
  else if j = 15 then .pop
  else .keep

private def rowAdvance : Block 18 := (Block.atom (shiftCursor false)).seq (Block.atom (shiftCursor true))
def scheduleAdvance : Block 60 := liftBlock scheduleBank rowAdvance

def advanceScheduleStore (q : Store 18) : Store 18 :=
  put (put (put (put q 3 (true::q 3)) 4 (true::true::q 4)) 5 (true::true::q 5)) 15 (q 15).tail

theorem scheduleAdvance_runs (q : Store 18) :
    scheduleAdvance.Run (scheduleFrame q) 4 (scheduleFrame (advanceScheduleStore q)) := by
  let mid := update (shiftCursor false (tops q)) q
  have left := Block.atom_run (shiftCursor false) q
  have right := Block.atom_run (shiftCursor true) mid
  have state : update (shiftCursor true (tops mid)) mid = advanceScheduleStore q := by
    funext j
    fin_cases j <;> rfl
  rw [state] at right
  exact lift_first_run (fun _ : Bank 40 => []) (Block.seq_run left right)

theorem advanceSchedule_ordinals (q : Store 18) (i rest : Nat)
    (idx : q 3 = marks i) (pos : q 4 = marks (2*i)) (neg : q 5 = marks (2*i+1))
    (fuel : q 15 = marks (rest+1)) :
    let z := advanceScheduleStore q
    z 3 = marks (i+1) ∧ z 4 = marks (2*(i+1)) ∧ z 5 = marks (2*(i+1)+1) ∧ z 15 = marks rest := by
  dsimp only
  have p : 2*(i+1) = (2*i+1)+1 := by omega
  have n : 2*(i+1)+1 = ((2*i+1)+1)+1 := by omega
  refine ⟨?_,?_,?_,?_⟩
  · change true::q 3 = _
    rw [idx,marks_cons]
  · change true::true::q 4 = _
    rw [pos,marks_cons,marks_cons,p]
  · change true::true::q 5 = _
    rw [neg,marks_cons,marks_cons,n]
  · change (q 15).tail = _
    rw [fuel,← marks_cons]
    rfl

theorem advanceSchedule_other (q : Store 18) (j : Bank 18) (h₁ : j ≠ 3)
    (h₂ : j ≠ 4) (h₃ : j ≠ 5) (h₄ : j ≠ 15) :
    advanceScheduleStore q j = q j := by
  simp only [advanceScheduleStore,put_other _ h₁,put_other _ h₂,put_other _ h₃,put_other _ h₄]

theorem scheduleCursor_empty (q : Store 18) (h : q 15 = []) :
    nonempty (scheduleBank 15) (tops (scheduleFrame q)) = false := by
  change ((scheduleFrame q (scheduleBank 15)).head?).isSome = false
  rw [show scheduleFrame q (scheduleBank 15) = q 15 from twoStores_left q _ 15,h]
  rfl

theorem scheduleCursor_live (q : Store 18) (rest : Nat) (h : q 15 = marks (rest+1)) :
    nonempty (scheduleBank 15) (tops (scheduleFrame q)) = true := by
  change ((scheduleFrame q (scheduleBank 15)).head?).isSome = true
  rw [show scheduleFrame q (scheduleBank 15) = q 15 from twoStores_left q _ 15,h,← marks_cons]
  rfl

#print axioms scheduleAdvance_runs

end WidthPaper.ReductionComplete.Normalize
