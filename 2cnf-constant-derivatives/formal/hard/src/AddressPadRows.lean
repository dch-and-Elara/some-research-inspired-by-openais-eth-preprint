import AddressInspectRows

set_option autoImplicit false

namespace WidthPaper.ReductionComplete.Normalize

open ReadTwo FinalHard.Blocks StackWire

/-- Add repeat copies of the last table row. The count is unary and the
accumulator is reversed, so each iteration adds one tag using the original
finite-stack writer. Neither the template nor other banks are modified. -/
def paddingState (base : Store 12) (row out : Word) (copies : Nat) : Store 12 :=
  put (put (put (put (put base 3 row) 4 (marks copies)) 7 []) 8 out) 9 []

private def emitPadding : Block 12 :=
  (copyForward 3 7 9).seq ((emitKeyAt 7 8 9 (by decide) (by decide) (by decide)).seq
    (changeOne 4 .pop))

def repeatAddressRow : Block 12 := Block.loop (nonempty 4) emitPadding

private theorem emitPadding_runs (base : Store 12) (row out : Word) (n : Nat) :
    emitPadding.Run (paddingState base row out (n+1)) (8*row.length+6)
      (paddingState base row ((StackLookup.field row).reverse++out) n) := by
  let s := paddingState base row out (n+1)
  let m := put s 7 row
  let p := put (put m 7 []) 8 ((StackLookup.field row).reverse++out)
  have first := copyForward_runs (3 : Bank 12) 7 9 (by decide) (by decide) (by decide) s rfl
  rw [show s 3 = row from rfl,show s 7 = [] from rfl,List.append_nil] at first
  have second := emitKeyAt_runs (7 : Bank 12) 8 9 (by decide) (by decide) (by decide) m
  rw [show m 7 = row from rfl,show m 8 = out from rfl] at second
  have third := changeOne_run (k:=12) 4 .pop p
  have state : put p 4 (StackOp.apply .pop (p 4)) =
      paddingState base row ((StackLookup.field row).reverse++out) n := by
    funext j
    fin_cases j <;> rfl
  rw [state] at third
  have cost : 6*row.length+2+(2*row.length+2+2) = 8*row.length+6 := by omega
  rw [← cost]
  exact Block.seq_run first (Block.seq_run second third)

theorem repeatAddressRow_runs (base : Store 12) (row out : Word) (n : Nat) :
    repeatAddressRow.Run (paddingState base row out n) ((8*row.length+7)*n+1)
      (paddingState base row ((taggedRows (List.replicate n row)).reverse++out) 0) := by
  induction n generalizing out with
  | zero =>
    simpa only [List.replicate_zero,taggedRows,List.flatMap_nil,List.reverse_nil,List.nil_append,
      Nat.mul_zero,Nat.zero_add] using
      (show repeatAddressRow.Run (paddingState base row out 0) 1
        (paddingState base row out 0) from Block.loop_done rfl)
  | succ n ih =>
    have guard : nonempty 4 (tops (paddingState base row out (n+1))) = true := rfl
    have step := Block.loop_step guard (emitPadding_runs base row out n)
      (ih ((StackLookup.field row).reverse++out))
    have cost : 8*row.length+6+((8*row.length+7)*n+1)+1 = (8*row.length+7)*(n+1)+1 := by
      rw [Nat.mul_succ]
      omega
    simpa only [cost,List.replicate_succ,taggedRows,List.flatMap_cons,List.reverse_append,
      List.append_assoc] using step

#print axioms repeatAddressRow_runs

end WidthPaper.ReductionComplete.Normalize

