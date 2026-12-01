import DenseTableWord
import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace WidthPaper.ReductionComplete.DenseTable

open FinalHard.Blocks ReadTwo

private def copyOp (op₀ op₅ : StackOp) (i : Bank 4) : StackOp :=
  if i.val = 0 then op₀ else if i.val = 5 then op₅ else .keep

/-- Keep the query's exact tagged representation while the table is built
from the rest of the same input word. -/
abbrev saveQuery : Block 4 where
  states := 3
  entry := 0
  action q v :=
    let go (r : Fin 3) (b : Bool) := some (r,copyOp .pop (.push b))
    match q.val,v 0 with
    | 0,some b => go (if b then 1 else 2) b
    | 1,some b => go 0 b
    | _,_ => none

private theorem copy_step {base : Store 4} {q q' : Fin 3} {i acc : Word} {b : Bool}
    {t : Nat} {out : Store 4}
    (h : saveQuery.action q (tops (regs (put base 5 acc) (b::i) [] [] [])) =
      some (q',copyOp .pop (.push b)))
    (later : saveQuery.Exec q' (regs (put base 5 (b::acc)) i [] [] []) t out) :
    saveQuery.Exec q (regs (put base 5 acc) (b::i) [] [] []) (t+1) out := by
  apply Block.Exec.step h
  have eq : update (copyOp .pop (.push b)) (regs (put base 5 acc) (b::i) [] [] []) =
      regs (put base 5 (b::acc)) i [] [] [] := by
    funext j
    fin_cases j <;> rfl
  rwa [eq]

theorem saveQuery_runs (base : Store 4) (key tail acc : Word) :
    saveQuery.Run (regs (put base 5 acc) (StackLookup.field key++tail) [] [] [])
      (2*key.length+2) (regs (put base 5 ((StackLookup.field key).reverse++acc)) tail [] [] []) := by
  induction key generalizing acc with
  | nil =>
    exact copy_step (q' := 2) rfl (.done (by cases tail <;> rfl))
  | cons b bs ih =>
    have a := copy_step (q := 1) (q' := 0) (i := StackLookup.field bs ++ tail)
      (b := b) (acc := true::acc) rfl (ih (b::true::acc))
    have c := copy_step (q := 0) (q' := 1) (i := b::(StackLookup.field bs++tail))
      (b := true) (acc := acc) rfl a
    have ht : 2*bs.length+2+1+1 = 2*(b::bs).length+2 := by simp; omega
    rw [ht] at c
    simpa only [StackLookup.field,List.cons_append,List.reverse_cons,
      List.append_assoc,List.singleton_append] using c

private theorem query_tag_length (key : Word) : (StackLookup.field key).length = 2*key.length+1 := by
  induction key with
  | nil => rfl
  | cons b bs ih => simp only [StackLookup.field,List.length_cons,ih]; omega

private def prep : Block 4 := saveQuery.seq (emit.seq ((move 2 1).seq (move 5 1)))

def prepProgram : Program := .primitive prep.machine

theorem prepare_query_runs (key : Word) (keys : List Word) :
    ∃ t ≤ 8*key.length+4*(keyWire keys).length+(9*keys.length+7)*keys.length+8,
      prepProgram.Runs (StackLookup.field key ++ keyWire keys) t
        (StackLookup.inputWord key (rows keys 0)) := by
  let base : Store 4 := fun _ => []
  let kept := put base 5 (StackLookup.field key).reverse
  let table := rowWire keys 0
  have read := saveQuery_runs base key (keyWire keys) []
  simp only [List.append_nil] at read
  obtain ⟨t,ht,hr⟩ := emit_runs kept keys [] 0 keys.length (by simp)
  simp only [List.append_nil,Nat.zero_add] at hr ht
  let mid := regs kept [] table.reverse (marks keys.length) []
  have write := move_run (k:=4) 2 1 (by decide) mid
  have m₂ : mid 2 = table.reverse := rfl
  have m₁ : mid 1 = [] := rfl
  rw [m₂,m₁,List.length_reverse,List.reverse_reverse,List.append_nil] at write
  let after := put (put mid 2 []) 1 table
  have writeQuery := move_run (k:=4) 5 1 (by decide) after
  have q₅ : after 5 = (StackLookup.field key).reverse := rfl
  have q₁ : after 1 = table := rfl
  rw [q₅,q₁,List.length_reverse,List.reverse_reverse] at writeQuery
  have run := Block.seq_run read (Block.seq_run hr (Block.seq_run write writeQuery))
  have init : prep.machine.initial (StackLookup.field key ++ keyWire keys) =
      ⟨prep.entry,regs (put base 5 []) (StackLookup.field key ++ keyWire keys) [] [] []⟩ := by
    unfold Machine.initial
    apply congrArg (fun st : Store 4 => (⟨prep.entry,st⟩ : Frame prep.machine))
    funext j
    fin_cases j <;> rfl
  have keyLen := query_tag_length key
  have length_est := rowWire_bound keys 0 keys.length (by simp)
  have hm : (9*keys.length+7)*keys.length =
      (3*keys.length+4)*keys.length+3*((2*keys.length+1)*keys.length) := by ring
  refine ⟨2*key.length+2+(t+((3*table.length+1)+(3*(StackLookup.field key).length+1))),?_,.primitive ?_⟩
  · change table.length ≤ _ at length_est
    rw [keyLen]
    have combined : t+3*table.length ≤ 4*(keyWire keys).length+(9*keys.length+7)*keys.length+1 := by
      rw [hm]
      omega
    omega
  · rw [init]
    simpa only [StackLookup.inputWord,put_here] using run.physical

#print axioms saveQuery_runs
#print axioms prepare_query_runs

end WidthPaper.ReductionComplete.DenseTable

