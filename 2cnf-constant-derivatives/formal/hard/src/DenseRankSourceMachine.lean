import DenseBridgeBanks
import DenseRescanWithRows
import DenseBackfillCost
import DenseRankClauseLoop

set_option autoImplicit false

namespace WidthPaper.ReductionComplete.Normalize

open FinalHard.Blocks ReadTwo StackWire

private abbrev H : Nat := rowsMachine.work+8
private abbrev rawBank : Bank H := ⟨rowsMachine.work+4,by change rowsMachine.work+4 < rowsMachine.work+8+2; omega⟩
private abbrev leftSide := firstBanks H 26
private abbrev rightSide := nextBanks H 26

/-- One primitive machine keeps the physically produced table, reopens
the actual clause records, and writes back the rank of every occurrence
of every surviving clause. At this stage source clause and literal order
and non-tautological duplicates are retained. -/
def backfillFromSource : Block (H+28) :=
  (liftBlock leftSide rescanWithRows).seq
    ((move (leftSide rawBank) (rightSide 7)).seq
      ((move (rightSide 7) (rightSide (clauseBank 0))).seq
        ((move (leftSide 1) (rightSide 7)).seq
          ((move (rightSide 7) (rightSide (rankBank 5))).seq
            ((liftBlock rightSide backfillClauses).seq
              (move (rightSide (rankBank 13)) (leftSide 1)))))))

def rankSourceMachine : Machine := backfillFromSource.machine

def rankSourceCost (L : Nat) : Nat :=
  4069*L+99+(sortStepCost L L+1)*L+18*(L*(2*L+1))+(27*L+7)*(3*L)+
    6*(24*L*L+6*L)+4*((700+120*slotBudget L+2601)*L+1)

theorem rankSourceMachine_runs (s : SAT3) :
    ∃ t ≤ rankSourceCost s.word.length,
      rankSourceMachine.Runs (rankSourceMachine.initial s.word) t
        (s.clauses.flatMap (chosenDenseClause s)) := by
  let W := s.clauses.flatMap (chosenDenseClause s)
  let R := DenseInput.records s.clauses
  let T := DenseTable.rowWire (DenseRank.sparseKeys s) 0
  let L := s.word.length
  let blank : Store 26 := fun _ => []
  obtain ⟨u,hu,p,pre,ht,hr⟩ := rescanWithRows_runs s
  have records : p rawBank = R := hr
  have prep := lift_first_run blank pre
  rw [twoStores_initial rescanWithRows backfillFromSource s.word] at prep
  let p₁ := put p rawBank []
  let p₂ := put p₁ 1 []
  let q₁ := put blank 7 R.reverse
  let q₂ := put blank (clauseBank 0) R
  let q₃ := put q₂ 7 T.reverse
  let q₄ := clauseAndRanks (clauseState R []) (readyRanks T [])
  let q₅ := clauseAndRanks (clauseState [] []) (readyRanks T W.reverse)
  have a := move_run (leftSide rawBank) (rightSide 7)
    (Ne.symm (bank_groups_disjoint _ _)) (twoStores p blank)
  simp only [twoStores_left,twoStores_right,twoStores_put_first,twoStores_put_next,
    records,show blank 7 = [] from rfl,List.append_nil] at a
  have b := move_run (rightSide 7) (rightSide (clauseBank 0)) (by decide) (twoStores p₁ q₁)
  simp only [twoStores_right,twoStores_put_next,show q₁ 7 = R.reverse from rfl,
    show q₁ (clauseBank 0) = [] from rfl,List.length_reverse,List.reverse_reverse,List.append_nil] at b
  have bFormat : put (put q₁ 7 []) (clauseBank 0) R = q₂ := by
    funext j
    fin_cases j <;> rfl
  rw [bFormat] at b
  have c := move_run (leftSide 1) (rightSide 7)
    (Ne.symm (bank_groups_disjoint _ _)) (twoStores p₁ q₂)
  have pTable : p₁ 1 = T := (put_other _ (by decide : (1 : Bank H) ≠ rawBank) _).trans ht
  simp only [twoStores_left,twoStores_right,twoStores_put_first,twoStores_put_next,
    pTable,show q₂ 7 = [] from rfl,List.append_nil] at c
  have d := move_run (rightSide 7) (rightSide (rankBank 5)) (by decide) (twoStores p₂ q₃)
  simp only [twoStores_right,twoStores_put_next,show q₃ 7 = T.reverse from rfl,
    show q₃ (rankBank 5) = [] from rfl,List.length_reverse,List.reverse_reverse,List.append_nil] at d
  have dFormat : put (put q₃ 7 []) (rankBank 5) T = q₄ := by
    funext j
    fin_cases j <;> rfl
  rw [dFormat] at d
  obtain ⟨v,hv,body⟩ := backfillClauses_runs s s.clauses (fun _ h => h) [] (slotBudget L)
    (fun cl hc l hl => slotTime_bound s cl hc l hl)
  simp only [List.append_nil] at body
  have sizeOfOutput : W.length ≤ v := by
    have h := grow_on_bank body (rankBank 13)
    change (q₅ (rankBank 13)).length ≤ (q₄ (rankBank 13)).length+v at h
    simpa only [show q₅ (rankBank 13) = W.reverse from rfl,show q₄ (rankBank 13) = [] from rfl,
      List.length_reverse,List.length_nil,Nat.zero_add] using h
  have e := lift_next_run p₂ body
  have f := move_run (rightSide (rankBank 13)) (leftSide 1)
    (bank_groups_disjoint _ _) (twoStores p₂ q₅)
  simp only [twoStores_right,twoStores_left,twoStores_put_next,twoStores_put_first,
    show q₅ (rankBank 13) = W.reverse from rfl,show p₂ 1 = [] from put_here ..,
    List.length_reverse,List.reverse_reverse,List.append_nil] at f
  have run := Block.seq_run prep (Block.seq_run a (Block.seq_run b
    (Block.seq_run c (Block.seq_run d (Block.seq_run e f)))))
  have output : (twoStores (put p₂ 1 W) (put q₅ (rankBank 13) [])) 1 = W := by
    change (twoStores (put p₂ 1 W) (put q₅ (rankBank 13) [])) (leftSide 1) = W
    rw [twoStores_left,put_here]
  have fitR : R.length ≤ L := by
    have h := DenseInput.records_length s.clauses
    have eq : s.word.length = (natWord s.n).length+(natWord s.clauses.length).length+
        (s.clauses.flatMap (listWord literalWord)).length := by simp [SAT3.word,listWord,Nat.add_assoc]
    change R.length ≤ (s.clauses.flatMap (listWord literalWord)).length at h
    change _ ≤ s.word.length
    omega
  have fitT : T.length ≤ 24*L*L+6*L := rankRow_size s
  have boundV := Nat.mul_le_mul_left (700+120*slotBudget L+2601) fitR
  let t := u+(3*R.length+1+(3*R.length+1+(3*T.length+1+
    (3*T.length+1+(v+(3*W.length+1))))))
  refine ⟨t,?_,?_⟩
  · change t ≤ rankSourceCost L
    unfold rankSourceCost
    change v ≤ (700+120*slotBudget L+2601)*R.length+1 at hv
    change u ≤ 4063*L+94+(sortStepCost L L+1)*L+18*(L*(2*L+1))+(27*L+7)*(3*L) at hu
    dsimp only [t]
    omega
  · change backfillFromSource.machine.Runs (backfillFromSource.machine.initial s.word) t W
    exact output ▸ run.physical

#print axioms rankSourceMachine_runs

end WidthPaper.ReductionComplete.Normalize

