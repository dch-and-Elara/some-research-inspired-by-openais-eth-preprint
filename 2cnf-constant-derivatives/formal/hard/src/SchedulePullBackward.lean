import SchedulePullBank

set_option autoImplicit false

namespace WidthPaper.ReductionComplete.Normalize

open FinalHard.Blocks StackWire

/-- Read a reverse-output stream in forward order in the next block. -/
def pullBackward {d k : Nat} (source : Bank d) (target stage scratch : Bank k) :
    Block (d+k+2) :=
  (pullBank source stage scratch).seq (move (nextBanks d k stage) (nextBanks d k target))

theorem pullBackward_runs {d k : Nat} (source : Bank d) (target stage scratch : Bank k)
    (ts : target ≠ stage) (ss : stage ≠ scratch) (s : Store d) (q : Store k)
    (temporary : q stage = []) (empty : q scratch = []) :
    (pullBackward source target stage scratch).Run (twoStores s q) (9*(s source).length+3)
      (twoStores s (put q target ((s source).reverse++q target))) := by
  let r := nextBanks d k
  let p := put q stage (s source)
  have A := pullBank_runs source stage scratch ss s q empty
  rw [temporary,List.append_nil] at A
  have B := move_run (r stage) (r target) (fun e => ts (r.injective e)) (twoStores s p)
  have drop : put p stage [] = q := by
    rw [show put p stage [] = put q stage [] from put_again ..,← temporary,put_same]
  simp only [r,twoStores_right,twoStores_put_next,show p stage = s source from put_here ..,
    show p target = q target from put_other _ ts _,drop] at B
  rw [show 9*(s source).length+3 = (6*(s source).length+2)+(3*(s source).length+1) by omega]
  exact Block.seq_run A B

#print axioms pullBackward_runs

end WidthPaper.ReductionComplete.Normalize
