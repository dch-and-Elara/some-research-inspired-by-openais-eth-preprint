import PhysicalScheduler
import RegisterMove

namespace WidthPaper.ReadTwo.Complete.PhysicalScheduler
open StackBlocks
set_option autoImplicit false

private def budgetState (r : Bank Word) (ds out : Word) :=
  StackBlocks.set (StackBlocks.set r budget ds) output out

private theorem budget_loop (r : Bank Word) (ds tail : Word) :
    Exec (loop (occupied budget) (moveTop budget output ++ push output true))
      (budgetState r ds (false::tail)) (4*ds.length+1)
      (budgetState r [] (StackLookup.field ds.reverse++tail)) := by
  have gen (w acc : Word) : Exec (loop (occupied budget) (moveTop budget output ++ push output true))
      (budgetState r w acc) (4*w.length+1)
      (budgetState r [] (w.reverse.flatMap (fun b => [true,b])++acc)) := by
    induction w generalizing acc with
    | nil => exact exe_stop _ _ _ rfl
    | cons b w ih =>
      let s := budgetState r (b::w) acc
      have one := moveTop_spec s budget output (by decide) b w rfl
      have e : StackBlocks.set (StackBlocks.set s budget w) output (b::s output) = budgetState r w (b::acc) := by
        funext k
        fin_cases k <;> rfl
      rw [e] at one
      have two := push_spec (budgetState r w (b::acc)) output true
      have e' : StackBlocks.set (budgetState r w (b::acc)) output (true::budgetState r w (b::acc) output) =
          budgetState r w (true::b::acc) := Function.update_idem ..
      rw [e'] at two
      have h := exe_again (occupied budget) (moveTop budget output ++ push output true)
        (r := s) rfl (exe_append one two) (ih (true::b::acc))
      simpa [s,List.reverse_cons,List.append_assoc,Nat.mul_add,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using h
  have form (w : Word) : StackLookup.field w = w.flatMap (fun b => [true,b]) ++ [false] := by
    induction w with
    | nil => rfl
    | cons b w ih => simp [StackLookup.field,ih]
  simpa [form,List.append_assoc] using gen ds (false::tail)

/-- The very last scheduler block lays out the binary budget followed by
all event bytes in forward order. Its time uses their bit lengths. -/
theorem finish_wire (r : Bank Word) (ds : Word) (es : List EventCode)
    (digits : r budget = ds.reverse) (acc : r events = (eventWord es).reverse) (empty : r output = []) :
    ∃ s : Bank Word,
      Exec finishWire r (3*(eventWord es).length+4*ds.length+3) s ∧ s output = Budget.input ds es := by
  let a := StackBlocks.set (StackBlocks.set r events []) output (eventWord es)
  have h := reverse_spec r events output (by decide)
  rw [acc,empty,List.length_reverse,List.reverse_reverse,List.append_nil] at h
  have aOut : a output = eventWord es := rfl
  have aBud : a budget = ds.reverse := digits
  have one := push_spec a output false
  rw [aOut] at one
  have eq : budgetState a ds.reverse (false::eventWord es) = StackBlocks.set a output (false::eventWord es) := by
    rw [← aBud]
    simp [budgetState,StackBlocks.set,Function.update_eq_self]
  have run := budget_loop a ds.reverse (eventWord es)
  rw [eq,List.reverse_reverse,List.length_reverse] at run
  refine ⟨budgetState a [] (StackLookup.field ds++eventWord es),?_,rfl⟩
  have all := exe_append (exe_append h one) run
  convert all using 1
  omega

#print axioms finish_wire
end WidthPaper.ReadTwo.Complete.PhysicalScheduler
