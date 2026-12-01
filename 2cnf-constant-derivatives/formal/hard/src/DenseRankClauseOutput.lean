import DenseRankSlots

set_option autoImplicit false

namespace WidthPaper.ReductionComplete.Normalize

open FinalHard.Blocks ReadTwo

private def pushClauseBit (j : Bank 12) : Block 26 := Block.atom fun v i =>
  if i = rankBank 13 then .push (v (clauseBank j) |>.getD false) else .keep

private theorem pushClauseBit_runs (j : Bank 12) (a : Store 12) (tab acc : Word)
    (flag : Bool) (h : (a j).head? = some flag) :
    (pushClauseBit j).Run (clauseAndRanks a (readyRanks tab acc)) 2
      (clauseAndRanks a (readyRanks tab (flag::acc))) := by
  let st := clauseAndRanks a (readyRanks tab acc)
  have r := Block.atom_run (k:=26) (fun v i =>
    if i = rankBank 13 then .push ((v (clauseBank j)).getD false) else .keep) st
  have eq : update (fun i =>
      if i = rankBank 13 then .push ((tops st (clauseBank j)).getD false) else .keep) st =
      put st (rankBank 13) (flag::acc) := by
    funext i
    by_cases q : i = rankBank 13 <;> simp [update,put,tops,st,readyRanks,rankRegisters,q,h,StackOp.apply]
  rw [eq,put_right] at r
  have done : put (readyRanks tab acc) 13 (flag::acc) = readyRanks tab (flag::acc) := by
    funext k
    fin_cases k <;> rfl
  rw [done] at r
  exact r

def writeArity : Block 26 := (pushClauseBit 2).seq (pushClauseBit 13)

private theorem writeArity_runs (a : Store 12) (tab acc : Word) (n : Nat)
    (lo : a 2 = [n%2 == 1]) (hi : a 13 = [n/2 == 1]) :
    writeArity.Run (clauseAndRanks a (readyRanks tab acc)) 4
      (clauseAndRanks a (readyRanks tab ((DenseInput.arityBits n).reverse++acc))) := by
  have low := pushClauseBit_runs 2 a tab acc (n%2 == 1) (by rw [lo]; rfl)
  have high := pushClauseBit_runs 13 a tab ((n%2 == 1)::acc) (n/2 == 1) (by rw [hi]; rfl)
  exact Block.seq_run low high

def orderedSlots : List (Fin 3) := [0,1,2]

private def atSlot {n : Nat} (c : List (Literal n)) (i : Fin 3) : Option (Literal n) :=
  c[i.val]?

private theorem slot_mem {n : Nat} (xs : List (Literal n)) (i : Nat) {lit : Literal n}
    (h : xs[i]? = some lit) : lit ∈ xs := by
  induction xs generalizing i with
  | nil => simp at h
  | cons a xs ih =>
    cases i with
    | zero =>
      have e : a = lit := Option.some.inj h
      rw [← e]
      exact List.mem_cons_self
    | succ i =>
      exact List.mem_cons_of_mem _ (ih i h)

private theorem orderedSlots_exact {n : Nat} (c : List (Literal n)) (cap : c.length ≤ 3) :
    orderedSlots.filterMap (atSlot c) = c := by
  rcases c with _ | ⟨a,_ | ⟨b,_ | ⟨d,_ | ⟨e,tail⟩⟩⟩⟩
  · rfl
  · rfl
  · rfl
  · rfl
  · simp at cap

def denseClauseRecord (s : SAT3) (c : List (Literal s.n)) : Word :=
  DenseInput.arityBits c.length ++ c.flatMap (rankField s)

def writeGoodClause : Block 26 := writeArity.seq (rankSlots orderedSlots)

theorem writeGoodClause_runs (s : SAT3) (c : List (Literal s.n)) (hc : c ∈ s.clauses)
    (good : CNFTrace.tautological c = false) (a : Store 12) (tail acc : Word)
    (loaded : ∀ j : Bank 12, j ≠ 1 →
      a j = loadedClause (clauseState (DenseInput.clauseRecord c++tail) []) c tail j)
    (V : Nat) (cost : ∀ l ∈ c, slotTime s l ≤ V) :
    let tab := DenseTable.rowWire (DenseRank.sparseKeys s) 0
    ∃ t ≤ 3*(V+2)+5, ∃ z,
      writeGoodClause.Run (clauseAndRanks a (readyRanks tab acc)) t
        (clauseAndRanks z (readyRanks tab ((denseClauseRecord s c).reverse++acc))) ∧
      z 0 = tail := by
  dsimp only
  let tab := DenseTable.rowWire (DenseRank.sparseKeys s) 0
  let b := loadedClause (clauseState (DenseInput.clauseRecord c++tail) []) c tail
  let arity := DenseInput.arityBits c.length
  have baselo : b 2 = [c.length%2 == 1] := by
    rcases c with _ | ⟨l,_ | ⟨m,_ | ⟨v,rest⟩⟩⟩ <;> rfl
  have basehi : b 13 = [c.length/2 == 1] := by
    rcases c with _ | ⟨l,_ | ⟨m,_ | ⟨v,rest⟩⟩⟩ <;> rfl
  have suffix : b 0 = tail := by
    rcases c with _ | ⟨l,_ | ⟨m,_ | ⟨v,rest⟩⟩⟩ <;> rfl
  have ok0 (j : Fin 3) : slotOK b (atSlot c) j := by
    rcases c with _ | ⟨l,_ | ⟨m,_ | ⟨v,rest⟩⟩⟩ <;> fin_cases j <;>
      simp [slotOK,b,atSlot,loadedClause,afterHeader,filled,clauseState,put,idBank,signBank]
  have ok (j : Fin 3) : slotOK a (atSlot c) j := by
    have id := loaded (idBank j) (by fin_cases j <;> decide)
    have sign := loaded (signBank j) (by fin_cases j <;> decide)
    have h := ok0 j
    unfold slotOK at h ⊢
    cases q : atSlot c j <;> simpa only [id,sign,q] using h
  have first := writeArity_runs a tab acc c.length ((loaded 2 (by decide)).trans baselo)
    ((loaded 13 (by decide)).trans basehi)
  obtain ⟨u,hu,z,r,hz⟩ :=
    rankSlots_runs s c hc good (atSlot c) orderedSlots (by decide) a (arity.reverse++acc)
      V (fun j _ => ok j) (fun j _ lit h => slot_mem c j.val h)
      (fun j _ lit h => cost lit (slot_mem c j.val h))
  rw [orderedSlots_exact c (s.sizeClause c hc)] at r
  have run := Block.seq_run first r
  refine ⟨4+u,?_,z,?_,hz.trans ((loaded 0 (by decide)).trans suffix)⟩
  · change u ≤ (V+2)*3+1 at hu
    omega
  · simpa only [denseClauseRecord,List.reverse_append,List.append_assoc] using run

#print axioms writeGoodClause_runs

end WidthPaper.ReductionComplete.Normalize

