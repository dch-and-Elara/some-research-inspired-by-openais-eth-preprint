import AddressGateWalk

set_option autoImplicit false

namespace WidthPaper.ReductionComplete.Normalize

open ReadTwo FinalHard.Blocks CNFCompiler

private def startAddressEq : Block 12 :=
  (appendGateAndCapture (.const true)).seq ((assignBank 2 6 10).seq (clear 2))

def emitAddressEquality : Block 12 := startAddressEq.seq addressAndWalk

def addressEqualityOutput (bits : Word) (pin fresh : Nat) : List (Gate Nat) × Nat × Nat :=
  let rest := addressWalkOutput bits pin (fresh+1) fresh
  (.const true::rest.1,rest.2.1,rest.2.2)

private theorem startAddressEq_runs (bits out : Word) (pin fresh old : Nat) :
    ∃ t ≤ 12*fresh+3*fresh+3*old+24,
      startAddressEq.Run (addressGateState bits out pin fresh old) t
        (addressGateState bits ((numberedGateWord (.const true)).reverse++out) pin (fresh+1) fresh) := by
  let s := addressGateState bits out pin fresh old
  obtain ⟨a,ha,gate⟩ := appendGateAndCapture_runs (.const true) s 0 0 fresh rfl rfl rfl rfl rfl
  let m := put (put (put s 2 (marks fresh)) 8
    ((numberedGateWord (.const true)).reverse++out)) 5 (marks (fresh+1))
  let p := put m 6 (marks fresh)
  have cp := assignBank_runs 2 6 10 (by decide) (by decide) (by decide) m rfl
  rw [show m 2 = marks fresh from rfl,show m 6 = marks old from rfl,marks_len,marks_len] at cp
  have wipe := clear_run (k:=12) 2 p
  rw [show p 2 = marks fresh from rfl,marks_len] at wipe
  have fmt : put p 2 [] =
      addressGateState bits ((numberedGateWord (.const true)).reverse++out) pin (fresh+1) fresh := by
    funext j
    fin_cases j <;> rfl
  rw [fmt] at wipe
  change a ≤ 3*([] : Word).length+6*fresh+8*(0+0)+20 at ha
  simp only [List.length_nil] at ha
  exact ⟨a+(3*old+1+(6*fresh+2)+(3*fresh+1)),by omega,
    Block.seq_run gate (Block.seq_run cp wipe)⟩

theorem emitAddressEquality_runs (bits out : Word) (pin fresh old U : Nat)
    (pins : pin+bits.length ≤ U) (free : fresh+1+2*bits.length ≤ U) :
    let ans := addressEqualityOutput bits pin fresh
    ∃ t ≤ 15*fresh+3*old+24+((100*(U+1)+1)*bits.length+1),
      emitAddressEquality.Run (addressGateState bits out pin fresh old) t
        (addressGateState [] ((gateStream ans.1).reverse++out) (pin+bits.length) ans.2.1 ans.2.2) := by
  obtain ⟨a,ha,first⟩ := startAddressEq_runs bits out pin fresh old
  obtain ⟨b,hb,rest⟩ := addressAndWalk_runs bits ((numberedGateWord (.const true)).reverse++out)
    pin (fresh+1) fresh U pins free (by omega)
  refine ⟨a+b,?_,?_⟩
  · omega
  · simpa only [addressEqualityOutput,gateStream,List.flatMap_cons,List.reverse_append,List.append_assoc]
      using Block.seq_run first rest

#print axioms emitAddressEquality_runs

end WidthPaper.ReductionComplete.Normalize

