import DenseRankClauseOutput

set_option autoImplicit false

namespace WidthPaper.ReductionComplete.Normalize

open FinalHard.Blocks ReadTwo StackWire

def chosenDenseClause (s : SAT3) (c : List (Literal s.n)) : Word :=
  if CNFTrace.tautological c then [] else denseClauseRecord s c

private def resetBanks : List (Bank 12) := [1,2,3,4,5,6,7,8,9,10,11,12,13]
private def badClause (v : Tops 26) : Bool := v (clauseBank 1) == some true

def backfillClause : Block 26 :=
  loadRankClause.seq
    ((Block.test badClause Block.skip writeGoodClause).seq
      (liftBlock clauseBank (clearSlots resetBanks)))

def backfillClauses : Block 26 := Block.loop (nonempty (clauseBank 0)) backfillClause

theorem grow_on_bank {k : Nat} {B : Block k} {q : Fin B.states} {s z : Store k} {t : Nat}
    (h : B.Exec q s t z) (j : Bank k) : (z j).length ≤ (s j).length+t := by
  induction h with
  | done _ => omega
  | @step q q' s op t out h r ih =>
    have cap : ((op j).apply (s j)).length ≤ (s j).length+1 := by
      cases op j with
      | keep => exact Nat.le_succ _
      | push b => exact le_rfl
      | pop =>
        cases s j with
        | nil => decide
        | cons b bs => change bs.length ≤ bs.length+1+1; omega
    change (out j).length ≤ ((op j).apply (s j)).length+t at ih
    omega

private theorem sum_bound (a : Store 12) (indices : List (Bank 12)) (bound : Nat)
    (h : ∀ i ∈ indices, (a i).length ≤ bound) :
    (indices.map fun i => (a i).length).sum ≤ indices.length*bound := by
  induction indices with
  | nil => simp
  | cons i rest ih =>
    have u := h i (by simp)
    have v := ih (fun j hj => h j (List.mem_cons_of_mem _ hj))
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.add_mul,Nat.one_mul]
    omega

private theorem resetFormat (a : Store 12) :
    clearState a resetBanks = clauseState (a 0) [] := by
  funext j
  fin_cases j <;> rfl

theorem backfillClause_runs (s : SAT3) (c : List (Literal s.n)) (hc : c ∈ s.clauses)
    (tail acc : Word) (V : Nat) (cost : ∀ l ∈ c, slotTime s l ≤ V) :
    let tab := DenseTable.rowWire (DenseRank.sparseKeys s) 0
    let raw := DenseInput.clauseRecord c
    ∃ t ≤ 700*raw.length+120*V+2600,
      backfillClause.Run
        (clauseAndRanks (clauseState (raw++tail) []) (readyRanks tab acc)) t
        (clauseAndRanks (clauseState tail [])
          (readyRanks tab ((chosenDenseClause s c).reverse++acc))) := by
  dsimp only
  let tab := DenseTable.rowWire (DenseRank.sparseKeys s) 0
  let raw := DenseInput.clauseRecord c
  let st := clauseState (raw++tail) []
  obtain ⟨u,hu,m,hr,flag,loaded⟩ := loadRankClause_runs c (s.sizeClause c hc) tail []
    (readyRanks tab acc)
  have ctrl : badClause (tops (clauseAndRanks m (readyRanks tab acc))) =
      CNFTrace.tautological c := by
    simpa only [badClause,tops,clauseAndRanks_left] using flag
  have found : ∃ v ≤ 3*(V+2)+6, ∃ a,
      (Block.test badClause Block.skip writeGoodClause).Run
        (clauseAndRanks m (readyRanks tab acc)) v
        (clauseAndRanks a (readyRanks tab ((chosenDenseClause s c).reverse++acc))) ∧ a 0 = tail := by
    by_cases bad : CNFTrace.tautological c = true
    · have h := Block.test_yes (cond:=badClause) (no:=writeGoodClause) (ctrl.trans bad)
        (Block.skip_run (clauseAndRanks m (readyRanks tab acc)))
      have suffix : loadedClause st c tail 0 = tail := by
        rcases c with _ | ⟨a,_ | ⟨b,_ | ⟨d,more⟩⟩⟩ <;> rfl
      refine ⟨2,by omega,m,?_,(loaded 0 (by decide)).trans suffix⟩
      simpa only [chosenDenseClause,if_pos bad,List.reverse_nil,List.nil_append] using h
    · have good := Bool.eq_false_of_not_eq_true bad
      obtain ⟨t,ht,a,h,hs⟩ := writeGoodClause_runs s c hc good m tail acc loaded V cost
      have run := Block.test_no (cond:=badClause) (yes:=Block.skip) (ctrl.trans good) h
      exact ⟨t+1,by omega,a,by simpa only [chosenDenseClause,if_neg bad] using run,hs⟩
  obtain ⟨v,hv,a,second,suffix⟩ := found
  let r := readyRanks tab ((chosenDenseClause s c).reverse++acc)
  have steps := Block.seq_run hr second
  have cap (i : Bank 12) (hit : i ∈ resetBanks) : (a i).length ≤ u+v := by
    have e : st i = [] := by
      fin_cases i <;> first
      | exact False.elim ((by decide : (0 : Bank 12) ∉ resetBanks) hit)
      | rfl
    have q := grow_on_bank steps (clauseBank i)
    change (clauseAndRanks a r (clauseBank i)).length ≤
      (clauseAndRanks st (readyRanks tab acc) (clauseBank i)).length+(u+v) at q
    simpa only [clauseAndRanks_left,e,List.length_nil,Nat.zero_add] using q
  have sum := sum_bound a resetBanks (u+v) cap
  obtain ⟨w,hw,reset⟩ := clearSlots_runs resetBanks a
  rw [resetFormat,suffix] at reset
  have clean := liftRun clauseBank (clauseAndRanks a r) reset
  rw [placed_left,placed_left] at clean
  refine ⟨u+(v+w),?_,Block.seq_run hr (Block.seq_run second clean)⟩
  change u ≤ 17*raw.length+51 at hu
  change w ≤ 3*(resetBanks.map fun i => (a i).length).sum+13+1 at hw
  change _ ≤ 13*(u+v) at sum
  change _ ≤ 700*raw.length+120*V+2600
  omega

theorem backfillClauses_runs (s : SAT3) (cs : List (List (Literal s.n)))
    (hs : ∀ c ∈ cs, c ∈ s.clauses) (acc : Word) (V : Nat)
    (cost : ∀ c ∈ cs, ∀ l ∈ c, slotTime s l ≤ V) :
    let tab := DenseTable.rowWire (DenseRank.sparseKeys s) 0
    ∃ t ≤ (700+120*V+2601)*(DenseInput.records cs).length+1,
      backfillClauses.Run
        (clauseAndRanks (clauseState (DenseInput.records cs) []) (readyRanks tab acc)) t
        (clauseAndRanks (clauseState [] [])
          (readyRanks tab ((cs.flatMap (chosenDenseClause s)).reverse++acc))) := by
  dsimp only
  induction cs generalizing acc with
  | nil => exact ⟨1,by simp [DenseInput.records],Block.loop_done rfl⟩
  | cons c cs ih =>
    obtain ⟨a,ha,one⟩ := backfillClause_runs s c (hs c (by simp)) (DenseInput.records cs) acc V
      (cost c (by simp))
    obtain ⟨b,hb,rest⟩ := ih (fun d hm => hs d (List.mem_cons_of_mem _ hm))
      ((chosenDenseClause s c).reverse++acc)
      (fun d hm => cost d (List.mem_cons_of_mem _ hm))
    let tab := DenseTable.rowWire (DenseRank.sparseKeys s) 0
    let input := DenseInput.clauseRecord c ++ DenseInput.records cs
    have go : nonempty (clauseBank 0)
        (tops (clauseAndRanks (clauseState input []) (readyRanks tab acc))) = true := rfl
    have run := Block.loop_step (cond:=nonempty (clauseBank 0)) go one rest
    have nonzero : 1 ≤ (DenseInput.clauseRecord c).length := by
      simp [DenseInput.clauseRecord,DenseInput.arityBits]
    have pay : 120*V+2601 ≤ (120*V+2601)*(DenseInput.clauseRecord c).length := by
      exact Nat.le_mul_of_pos_right _ nonzero
    refine ⟨a+b+1,?_,?_⟩
    · simp only [DenseInput.records,List.flatMap_cons,List.length_append,Nat.mul_add] at *
      have split : (700+120*V+2601)*(DenseInput.clauseRecord c).length =
          700*(DenseInput.clauseRecord c).length+(120*V+2601)*(DenseInput.clauseRecord c).length := by ring
      rw [split]
      omega
    · simpa only [DenseInput.records,List.flatMap_cons,List.reverse_append,List.append_assoc] using run

#print axioms backfillClause_runs
#print axioms backfillClauses_runs

end WidthPaper.ReductionComplete.Normalize

