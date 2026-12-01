import DenseCollectEmit

set_option autoImplicit false

namespace WidthPaper.ReductionComplete.Normalize

open FinalHard.Blocks

private theorem growth {k : Nat} {B : Block k} {q : Fin B.states} {s out : Store k}
    {t : Nat} (h : B.Exec q s t out) (i : Bank k) : (out i).length ≤ (s i).length+t := by
  induction h with
  | done _ => omega
  | @step q q' s op t out h r ih =>
    have fit : ((op i).apply (s i)).length ≤ (s i).length+1 := by
      cases op i with
      | keep => exact Nat.le_succ _
      | push b => exact le_rfl
      | pop =>
        cases s i with
        | nil => decide
        | cons x xs =>
          change xs.length ≤ xs.length+1+1
          omega
    change (out i).length ≤ ((op i).apply (s i)).length+t at ih
    omega

private theorem scratch_cap (out : Store 12) (t : Nat)
    (h : ∀ i ∈ scratch, (out i).length ≤ t) :
    (scratch.map fun i => (out i).length).sum ≤ 12*t := by
  have hs (xs : List (Bank 12)) (fit : ∀ i ∈ xs, (out i).length ≤ t) :
      (xs.map fun i => (out i).length).sum ≤ xs.length*t := by
    induction xs with
    | nil => simp
    | cons a as ih =>
      have x := fit a (by simp)
      have y := ih (fun j hm => fit j (by simp [hm]))
      simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.add_mul,Nat.one_mul]
      omega
  exact hs scratch h

private theorem clear_format (s : Store 12) :
    clearState s scratch = clauseState (s 0) (s 13) := by
  funext j
  fin_cases j <;> rfl

private def selectCond (v : Tops 12) : Bool := v 1 == some true

theorem collectClause_runs {n : Nat} (c : List (Literal n)) (cap : c.length ≤ 3) (tail acc : Word) :
    let w := DenseInput.clauseRecord c
    ∃ t ≤ 1000*(w.length+4), collectClause.Run (clauseState (w++tail) acc) t
      (clauseState tail ((selected c).reverse++acc)) := by
  dsimp only
  let w := DenseInput.clauseRecord c
  let start := clauseState (w++tail) acc
  have loaded_in : loadedClause start c tail 0 = tail := by
    rcases c with _ | ⟨a,_ | ⟨b,_ | ⟨d,rest⟩⟩⟩ <;> rfl
  have loaded_acc : loadedClause start c tail 13 = (c.length/2 == 1)::acc := by
    rcases c with _ | ⟨a,_ | ⟨b,_ | ⟨d,rest⟩⟩⟩ <;>
      simp [start,loadedClause,filled,afterHeader,clauseState,put,idBank,signBank]
  obtain ⟨u,hu,m,hm,verdict,kept⟩ := classifyClause_runs c cap tail acc
  have advance : ∃ v ≤ 2*w.length+13, ∃ out,
      (Block.test selectCond (changeOne 13 .pop) emitClauseKeys).Run m v out ∧
      out 0 = tail ∧ out 13 = (selected c).reverse++acc := by
    by_cases bad : CNFTrace.tautological c = true
    · have hyes : selectCond (tops m) = true := verdict.trans bad
      have hr := changeOne_run 13 .pop m
      let dst := put m 13 (StackOp.pop.apply (m 13))
      have h := Block.test_yes (cond:=selectCond) (no:=emitClauseKeys) hyes hr
      have x : dst 0 = tail := (kept 0 (by decide)).trans loaded_in
      have y : dst 13 = (selected c).reverse++acc := by
        simp [dst,selected,bad,(kept 13 (by decide)).trans loaded_acc,StackOp.apply]
      exact ⟨3,by omega,dst,h,x,y⟩
    · have hno : selectCond (tops m) = false := verdict.trans (Bool.eq_false_of_not_eq_true bad)
      have e := reduction_state c tail acc m kept
      obtain ⟨v,hv,done,hd,src,out⟩ := emitClauseKeys_runs c cap tail acc (m 1)
      change v ≤ 2*w.length+12 at hv
      rw [← e] at hd
      have h := Block.test_no (cond:=selectCond) (yes:=changeOne 13 .pop) hno hd
      exact ⟨v+1,by omega,done,h,src,by simpa only [selected,if_neg bad] using out⟩
  obtain ⟨v,hv,out,hd,h0,ho⟩ := advance
  have joined := Block.seq_run hm hd
  have per : ∀ i ∈ scratch, (out i).length ≤ u+v := by
    intro i hi
    have h := growth joined i
    have empty : start i = [] := by
      have hn₀ : i.val ≠ 0 := by
        intro e
        have q : i = 0 := Fin.ext e
        subst i
        exact (by decide : (0 : Bank 12) ∉ scratch) hi
      have hn₁₃ : i.val ≠ 13 := by
        intro e
        have q : i = 13 := Fin.ext e
        subst i
        exact (by decide : (13 : Bank 12) ∉ scratch) hi
      simp [start,clauseState,hn₀,hn₁₃]
    change (out i).length ≤ (start i).length+(u+v) at h
    simpa only [empty,List.length_nil,Nat.zero_add] using h
  obtain ⟨k,hk,h⟩ := clearSlots_runs scratch out
  rw [clear_format,h0,ho] at h
  have lim := scratch_cap out (u+v) per
  refine ⟨u+(v+k),?_,Block.seq_run hm (Block.seq_run hd h)⟩
  change k ≤ 3*(scratch.map fun i => (out i).length).sum+12+1 at hk
  change u ≤ 17*w.length+51 at hu
  change u+(v+k) ≤ 1000*(w.length+4)
  omega

theorem collect_runs {n : Nat} (cs : List (List (Literal n))) (h : ∀ c ∈ cs, c.length ≤ 3)
    (acc : Word) :
    ∃ t ≤ 4000*(DenseInput.records cs).length+1,
      collect.Run (clauseState (DenseInput.records cs) acc) t
        (clauseState [] ((cs.flatMap selected).reverse++acc)) := by
  induction cs generalizing acc with
  | nil => exact ⟨1,by simp [DenseInput.records],Block.loop_done rfl⟩
  | cons c cs ih =>
    obtain ⟨u,hu,hr⟩ := collectClause_runs c (h c (by simp)) (DenseInput.records cs) acc
    obtain ⟨v,hv,hs⟩ := ih (fun a ha => h a (by simp [ha])) ((selected c).reverse++acc)
    have cont : nonempty 0 (tops (clauseState (DenseInput.clauseRecord c++DenseInput.records cs) acc)) = true := rfl
    have run := Block.loop_step (cond:=nonempty 0) cont hr hs
    have positive : 2 ≤ (DenseInput.clauseRecord c).length := by
      simp [DenseInput.clauseRecord,DenseInput.arityBits]
    refine ⟨u+v+1,?_,?_⟩
    · simp only [DenseInput.records,List.flatMap_cons,List.length_append] at *
      omega
    · simpa only [DenseInput.records,List.flatMap_cons,List.reverse_append,List.append_assoc] using run

#print axioms collectClause_runs
#print axioms collect_runs

end WidthPaper.ReductionComplete.Normalize

