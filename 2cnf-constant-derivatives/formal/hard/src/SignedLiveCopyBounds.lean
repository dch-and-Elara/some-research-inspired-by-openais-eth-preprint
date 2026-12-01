import SignedCopyBounds

set_option autoImplicit false

namespace WidthPaper.ReductionComplete.Normalize

open FinalHard.Blocks StackWire ReadTwo

/-- Register allocation for successive copy queries. The search interval
is generated in banks 12 and 15, not appended from external information. -/
def liveCopyBounds : Block 34 :=
  (appendProductAfter (3 : Bank 16) 14 12).seq
    (liftBlock (firstBanks 16 16)
      ((copyForward 12 15 9).seq ((copyForward 14 15 9).seq (copyForward 2 12 9))))

def updateCopyBounds (s : Store 16) (lo hi : Nat) : Store 16 :=
  put (put s 12 (marks lo)) 15 (marks hi)

theorem liveCopyBounds_runs (s : Store 16) (v B j : Nat)
    (rv : s 3 = marks v) (rB : s 14 = marks B) (rj : s 2 = marks j)
    (rlo : s 12 = []) (rhi : s 15 = []) (clean : s 9 = []) :
    ∃ t ≤ copyBoundsBudget v B j,
      liveCopyBounds.Run (twoStores s (emptyStore 16)) t
        (twoStores (updateCopyBounds s (v*B+j) ((v+1)*B)) (emptyStore 16)) := by
  let p := v*B
  let a := put s 12 (marks p)
  let b := put a 15 (marks p)
  let c := put a 15 (marks ((v+1)*B))
  obtain ⟨u,hu,A⟩ := appendProductAfter_runs s 3 14 12 v B rv rB
  rw [rlo,List.append_nil] at A
  have Ha : a 9 = [] := (put_other _ (by decide) _).trans clean
  have F := copyMarks_runs a 12 15 9 (by decide) (by decide) (by decide) p 0
    (put_here ..) ((put_other _ (by decide) _).trans rhi) Ha
  rw [Nat.add_zero p] at F
  have br : b 14 = marks B :=
    (put_other _ (by decide) _).trans ((put_other _ (by decide) _).trans rB)
  have H := copyMarks_runs b 14 15 9 (by decide) (by decide) (by decide) B p br
    (put_here ..) ((put_other _ (by decide) _).trans Ha)
  have e : B+p=(v+1)*B := (Nat.add_comm B p).trans (Nat.succ_mul v B).symm
  rw [e,show put b 15 (marks ((v+1)*B)) = c from put_again ..] at H
  have cr : c 2 = marks j :=
    (put_other _ (by decide) _).trans ((put_other _ (by decide) _).trans rj)
  have ar : c 12 = marks p := (put_other _ (by decide) _).trans (put_here ..)
  have R := copyMarks_runs c 2 12 9 (by decide) (by decide) (by decide) j p cr ar
    ((put_other _ (by decide) _).trans Ha)
  have last : put c 12 (marks (j+p)) = updateCopyBounds s (v*B+j) ((v+1)*B) := by
    dsimp only [c,a,updateCopyBounds]
    rw [put_commute _ 15 12 _ _ (by decide),put_again,Nat.add_comm j p]
  rw [last] at R
  refine ⟨u+(6*p+2+(6*B+2+(6*j+2))),?_,?_⟩
  · unfold copyBoundsBudget
    change _ ≤ appendProductCost v B+6*(p+B+j)+6
    omega
  · exact Block.seq_run A (lift_first_run (emptyStore 16) (Block.seq_run F (Block.seq_run H R)))

#print axioms liveCopyBounds_runs
end WidthPaper.ReductionComplete.Normalize
