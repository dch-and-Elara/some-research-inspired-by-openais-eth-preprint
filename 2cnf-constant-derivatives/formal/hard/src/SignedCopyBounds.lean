import SignedRankAfter

set_option autoImplicit false

namespace WidthPaper.ReductionComplete.Normalize

open FinalHard.Blocks StackWire ReadTwo

theorem copyMarks_runs {k : Nat} (s : Store k) (src dst tmp : Bank k)
    (ab : src ≠ dst) (ac : src ≠ tmp) (bc : dst ≠ tmp)
    (a b : Nat) (x : s src = marks a) (y : s dst = marks b) (clean : s tmp = []) :
    (copyForward src dst tmp).Run s (6*a+2) (put s dst (marks (a+b))) := by
  have q := copyForward_runs src dst tmp ab ac bc s clean
  rwa [x,y,marks_len,marks_concat] at q

def copyBoundsRegs (v B j lo hi : Nat) : Store 5 :=
  put (put (put (put (put (emptyStore 5) 0 (marks v)) 1 (marks B)) 2 (marks j))
    3 (marks lo)) 4 (marks hi)

private abbrev boundsMain := firstBanks 5 16

def copyBounds : Block 23 :=
  (appendProductAfter 0 1 3).seq (liftBlock boundsMain
    ((copyForward 3 4 6).seq ((copyForward 1 4 6).seq (copyForward 2 3 6))))

def copyBoundsBudget (v B j : Nat) : Nat :=
  appendProductCost v B+6*(v*B+B+j)+6

/-- In one ordinary run, compute the actual group end and current copy ID
from the live vertex, block-size and local-slot registers. -/
theorem copyBounds_runs (v B j : Nat) :
    ∃ t ≤ copyBoundsBudget v B j,
      copyBounds.Run (twoStores (copyBoundsRegs v B j 0 0) (emptyStore 16)) t
        (twoStores (copyBoundsRegs v B j (v*B+j) ((v+1)*B)) (emptyStore 16)) := by
  let p := v*B
  let s := copyBoundsRegs v B j 0 0
  let q := copyBoundsRegs v B j p 0
  let r := copyBoundsRegs v B j p p
  let u := copyBoundsRegs v B j p ((v+1)*B)
  let w := copyBoundsRegs v B j (p+j) ((v+1)*B)
  obtain ⟨t,ht,A⟩ := appendProductAfter_runs s 0 1 3 v B rfl rfl
  have e : put s 3 (marks p++s 3) = q := by
    rw [show s 3=[] from rfl,List.append_nil]
    funext i; fin_cases i <;> rfl
  rw [e] at A
  have D := copyMarks_runs q 3 4 6 (by decide) (by decide) (by decide) p 0 rfl rfl rfl
  rw [Nat.add_zero p,show put q 4 (marks p) = r by
    dsimp only [q,r,copyBoundsRegs]; exact put_again ..] at D
  have E := copyMarks_runs r 1 4 6 (by decide) (by decide) (by decide) B p rfl rfl rfl
  have e' : B+p=(v+1)*B := (Nat.add_comm B p).trans (Nat.succ_mul v B).symm
  rw [e',show put r 4 (marks ((v+1)*B)) = u by
    dsimp only [r,u,copyBoundsRegs]; exact put_again ..] at E
  have F := copyMarks_runs u 2 3 6 (by decide) (by decide) (by decide) j p rfl rfl rfl
  rw [Nat.add_comm j p,show put u 3 (marks (p+j)) = w by
    funext i; fin_cases i <;> rfl] at F
  refine ⟨t+(6*p+2+(6*B+2+(6*j+2))),?_,?_⟩
  · change _ ≤ appendProductCost v B+6*(p+B+j)+6
    omega
  · exact Block.seq_run A (lift_first_run (emptyStore 16) (Block.seq_run D (Block.seq_run E F)))

theorem copyBoundsBudget_mono (v B j U : Nat) (hv : v ≤ U) (hB : B ≤ U) (hj : j ≤ U) :
    copyBoundsBudget v B j ≤ copyBoundsBudget U U U := by
  have p := Nat.mul_le_mul hv hB
  have c := appendProductCost_mono v B U U hv hB
  unfold copyBoundsBudget
  omega

#print axioms copyBounds_runs
end WidthPaper.ReductionComplete.Normalize
