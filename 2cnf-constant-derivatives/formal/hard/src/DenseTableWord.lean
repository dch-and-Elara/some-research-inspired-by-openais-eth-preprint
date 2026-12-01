import DenseTable
import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace WidthPaper.ReductionComplete.DenseTable

open FinalHard.Blocks ReadTwo

theorem rowWire_bound (xs : List Word) (i cap : Nat) (h : i+xs.length ≤ cap) :
    (rowWire xs i).length ≤ (keyWire xs).length + (2*cap+1)*xs.length := by
  induction xs generalizing i with
  | nil => simp [rowWire,rows,keyWire]
  | cons k ks ih =>
    have ih' := ih (i+1) (by simpa only [List.length_cons,Nat.add_right_comm] using h)
    have tag : ∀ w : Word, (StackLookup.field w).length = 2*w.length+1 := by
      intro w
      induction w with
      | nil => rfl
      | cons b bs ih => simp only [StackLookup.field,List.length_cons,ih]; omega
    simp only [rowWire,keyWire,rows,List.flatMap_cons,StackLookup.record,List.length_append,
      List.length_cons,marks_len,tag] at *
    rw [Nat.mul_add,Nat.mul_one]
    omega

private def compiler : Block 4 := emit.seq (move 2 1)

def program : Program := .primitive compiler.machine

/-- Turn the ordered sparse IDs into a physical key/rank table.
The caller supplies the keys, and the resulting table is serialized
on the output stack by the same execution. -/
theorem program_runs (keys : List Word) :
    ∃ t ≤ 4*(keyWire keys).length+(9*keys.length+7)*keys.length+2,
      program.Runs (keyWire keys) t (rowWire keys 0) := by
  let base := fun (_ : Bank 4) => ([] : Word)
  obtain ⟨t,ht,hr⟩ := emit_runs base keys [] 0 keys.length (by simp)
  simp only [List.append_nil,Nat.zero_add] at hr ht
  let mid := regs base [] (rowWire keys 0).reverse (marks keys.length) []
  have output := move_run (k:=4) 2 1 (by decide) mid
  have m₂ : mid 2 = (rowWire keys 0).reverse := rfl
  have m₁ : mid 1 = [] := rfl
  rw [m₂,m₁,List.length_reverse,List.reverse_reverse,List.append_nil] at output
  have run := Block.seq_run hr output
  have init : compiler.machine.initial (keyWire keys) =
      ⟨compiler.entry,regs base (keyWire keys) [] (marks 0) []⟩ := by
    unfold Machine.initial
    apply congrArg (fun s : Store 4 => (⟨compiler.entry,s⟩ : Frame compiler.machine))
    funext j
    fin_cases j <;> rfl
  have b := rowWire_bound keys 0 keys.length (by simp)
  refine ⟨t+(3*(rowWire keys 0).length+1),?_,.primitive ?_⟩
  · have hm : (9*keys.length+7)*keys.length =
        (3*keys.length+4)*keys.length+3*((2*keys.length+1)*keys.length) := by ring
    rw [hm]
    omega
  · rw [init]
    simpa only [put_here] using run.physical

#print axioms program_runs

end WidthPaper.ReductionComplete.DenseTable

