import ScheduleTransport

set_option autoImplicit false

namespace WidthPaper.ReductionComplete.Normalize

open ReadTwo FinalHard.Blocks StackWire

private def duplicateInitial {a b : Nat} : Block (a+b+2) :=
  copyForward (firstBanks a b 0) (nextBanks a b 0) (nextBanks a b 1)

def runBlocksOnInput {a b : Nat} (A : Block a) (B : Block b) : Block (a+b+2) :=
  duplicateInitial.seq ((liftBlock (firstBanks a b) A).seq (liftBlock (nextBanks a b) B))

/-- Run two fixed bank blocks on the same original word. The word is
copied by the primitive machine and the copy cost is charged. -/
theorem runBlocksOnInput_runs {a b : Nat} (A : Block a) (B : Block b) (w : Word)
    (p : Store a) (q : Store b) (u v : Nat)
    (first : A.Run (A.machine.initial w).stack u p) (second : B.Run (B.machine.initial w).stack v q) :
    (runBlocksOnInput A B).Run ((runBlocksOnInput A B).machine.initial w).stack
      (6*w.length+2+(u+v)) (twoStores p q) := by
  let left := (A.machine.initial w).stack
  let blank : Store b := fun _ => []
  let right := (B.machine.initial w).stack
  have cp := copyForward_runs (firstBanks a b 0) (nextBanks a b 0) (nextBanks a b 1)
    (bank_groups_disjoint _ _) (bank_groups_disjoint _ _) (by
      intro h
      have e := (nextBanks a b).injective h
      exact (show (0 : Bank b) ≠ 1 by
        intro h
        have hf := congrArg Fin.val h
        exact Nat.zero_ne_one hf) e)
    (twoStores left blank) ((twoStores_right ..).trans rfl)
  have mid : put blank 0 w = right := by
    funext j
    by_cases h : j = 0
    · subst j
      exact put_here ..
    · have hv : j.val ≠ 0 := fun v => h (Fin.ext v)
      change put blank 0 w j = if j.val = 0 then w else []
      rw [put_other _ h,if_neg hv]
  have start : duplicateInitial.Run (twoStores left blank) (6*w.length+2) (twoStores left right) := by
    simpa only [twoStores_left,twoStores_right,twoStores_put_next,show left 0 = w from rfl,
      show blank 0 = [] from rfl,List.append_nil,mid] using cp
  rw [@twoStores_initial a b A (runBlocksOnInput A B) w] at start
  exact Block.seq_run start (Block.seq_run (lift_first_run right first) (lift_next_run p second))

#print axioms runBlocksOnInput_runs

end WidthPaper.ReductionComplete.Normalize

