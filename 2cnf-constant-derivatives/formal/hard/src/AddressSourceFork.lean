import DensePrimitiveBlock
import DensePhysicalCopy
import DenseBridgeBanks

set_option autoImplicit false

namespace WidthPaper.ReductionComplete.Normalize

open FinalHard.Blocks StackWire

/-- Run two fixed transition tables sequentially on the same actual
SAT word. The copy and both runs are charged in the primitive stack
model. The outputs stay on disjoint banks for later in-place stages. -/
def sourceFork (m n : Machine) : Block (m.work+n.work+2) :=
  let l := firstBanks m.work n.work
  let r := nextBanks m.work n.work
  (copyForward (l 0) (r 0) (r 1)).seq
    ((liftBlock l (asBlock m)).seq (liftBlock r (asBlock n)))

theorem sourceFork_runs {m n : Machine} {input a b : Word} {u v : Nat}
    (first : m.Runs (m.initial input) u a) (second : n.Runs (n.initial input) v b) :
    ∃ p q, (sourceFork m n).Run ((sourceFork m n).machine.initial input).stack
        (6*input.length+2+(u+v)) (twoStores p q) ∧ p 1 = a ∧ q 1 = b := by
  let l := firstBanks m.work n.work
  let r := nextBanks m.work n.work
  let p₀ := (m.initial input).stack
  let q₀ := (n.initial input).stack
  let empty : Store n.work := fun _ => []
  let start := twoStores p₀ empty
  have rr : r 0 ≠ r 1 := by
    intro h
    have e := congrArg Fin.val (r.injective h)
    change 0 = 1 at e
    omega
  have a₁ : start (l 0) = input := (twoStores_left p₀ empty 0).trans rfl
  have z₀ : start (r 0) = [] := twoStores_right p₀ empty 0
  have z₁ : start (r 1) = [] := twoStores_right p₀ empty 1
  have copy := copyForward_runs (l 0) (r 0) (r 1)
    (bank_groups_disjoint _ _) (bank_groups_disjoint _ _) rr start z₁
  have putInput : put empty 0 input = q₀ := by
    funext j
    by_cases h : j = 0
    · subst j
      rfl
    · rw [put_other _ h]
      change [] = if j.val = 0 then input else []
      have ne : j.val ≠ 0 := fun hh => h (Fin.ext hh)
      rw [if_neg ne]
  have patch : put start (r 0) input = twoStores p₀ q₀ :=
    (twoStores_put_next p₀ empty 0 input).trans (congrArg (twoStores p₀) putInput)
  rw [a₁,z₀,List.append_nil,patch,show start = ((sourceFork m n).machine.initial input).stack from
      twoStores_initial (asBlock m) (sourceFork m n) input] at copy
  obtain ⟨p,runP,outP⟩ := primitive_frame first
  obtain ⟨q,runQ,outQ⟩ := primitive_frame second
  exact ⟨p,q,Block.seq_run copy (Block.seq_run (lift_first_run q₀ runP) (lift_next_run p runQ)),outP,outQ⟩

#print axioms sourceFork_runs

end WidthPaper.ReductionComplete.Normalize

