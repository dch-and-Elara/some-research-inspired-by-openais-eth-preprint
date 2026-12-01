import SchedulePullBank

set_option autoImplicit false

namespace WidthPaper.ReductionComplete.Normalize

open FinalHard.Blocks StackWire

structure BankPull (d k : Nat) (scratch : Bank k) where
  src : Bank d
  dst : Bank k
  apart : dst ≠ scratch

def pullPlan {d k : Nat} (scratch : Bank k) (moves : List (BankPull d k scratch)) : Block (d+k+2) :=
  moves.foldr (fun r rest => (pullBank r.src r.dst scratch).seq rest) Block.skip

def pulledStore {d k : Nat} {scratch : Bank k}
    (moves : List (BankPull d k scratch)) (s : Store d) (q : Store k) : Store k :=
  moves.foldl (fun p r => put p r.dst (s r.src++p r.dst)) q

def pullPlanTime {d k : Nat} {scratch : Bank k} (moves : List (BankPull d k scratch)) (s : Store d) : Nat :=
  (moves.map (fun r => 6*(s r.src).length+2)).sum+1

theorem pullPlan_runs {d k : Nat} (scratch : Bank k) (moves : List (BankPull d k scratch))
    (s : Store d) (q : Store k) (empty : q scratch = []) :
    (pullPlan scratch moves).Run (twoStores s q) (pullPlanTime moves s) (twoStores s (pulledStore moves s q)) := by
  induction moves generalizing q with
  | nil => exact Block.skip_run _
  | cons r rs ih =>
    have A := pullBank_runs r.src r.dst scratch r.apart s q empty
    have keep : put q r.dst (s r.src++q r.dst) scratch = [] :=
      (put_other _ r.apart.symm _).trans empty
    have B := ih (put q r.dst (s r.src++q r.dst)) keep
    have run := Block.seq_run A B
    simpa only [pullPlan,pullPlanTime,pulledStore,List.foldr_cons,List.foldl_cons,
      List.map_cons,List.sum_cons,Nat.add_assoc] using run

#print axioms pullPlan_runs

end WidthPaper.ReductionComplete.Normalize
