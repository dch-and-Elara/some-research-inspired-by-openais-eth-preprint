import DenseBackfillSlot

set_option autoImplicit false

namespace WidthPaper.ReductionComplete.Normalize

open FinalHard.Blocks ReadTwo

def maybeRankSlot (i : Fin 3) : Block 26 :=
  Block.test (nonempty (clauseBank (signBank i))) (writeRankSlot i) Block.skip

def rankSlots (is : List (Fin 3)) : Block 26 :=
  is.foldr (fun i rest => (maybeRankSlot i).seq rest) Block.skip

def rankField (s : SAT3) (lit : Literal s.n) : Word :=
  signedRankField lit.sign ((Emitter.usedIDs (CanonicalTrace.prune s)).idxOf lit.index)

def slotOK {n : Nat} (a : Store 12) (l : Fin 3 → Option (Literal n)) (i : Fin 3) : Prop :=
  match l i with
  | none => a (signBank i) = []
  | some lit => a (idBank i) = StackHeader.payload lit.index.val ∧ a (signBank i) = [lit.sign]

def slotTime (s : SAT3) (lit : Literal s.n) : Nat :=
  let tab := DenseTable.rowWire (DenseRank.sparseKeys s) 0
  let key := StackHeader.payload lit.index.val
  let K := (Emitter.usedIDs (CanonicalTrace.prune s)).idxOf lit.index
  28*(9*tab.length+25*key.length+2*K+36)+33*key.length+43

private theorem id_other {i j : Fin 3} (e : j ≠ i) : idBank j ≠ idBank i := by
  fin_cases i <;> fin_cases j <;> first | decide | contradiction

private theorem sign_other {i j : Fin 3} (e : j ≠ i) : signBank j ≠ signBank i := by
  fin_cases i <;> fin_cases j <;> first | decide | contradiction

private theorem apart (i j : Fin 3) : idBank i ≠ signBank j := by
  fin_cases i <;> fin_cases j <;> decide

private theorem clear_slot_other {n : Nat} (a : Store 12) (l : Fin 3 → Option (Literal n))
    {i j : Fin 3} (diff : j ≠ i) (h : slotOK a l j) :
    slotOK (put (put a (idBank i) []) (signBank i) []) l j := by
  have sign : (put (put a (idBank i) []) (signBank i) []) (signBank j) = a (signBank j) := by
    rw [put_other _ (sign_other diff),put_other _ (Ne.symm (apart i j))]
  have id : (put (put a (idBank i) []) (signBank i) []) (idBank j) = a (idBank j) := by
    rw [put_other _ (apart j i),put_other _ (id_other diff)]
  unfold slotOK at h ⊢
  cases e : l j <;> simpa only [id,sign,e] using h

theorem rankSlots_runs (s : SAT3) (c : List (Literal s.n)) (hc : c ∈ s.clauses)
    (good : CNFTrace.tautological c = false) (l : Fin 3 → Option (Literal s.n))
    (is : List (Fin 3)) (noDup : is.Nodup) (a : Store 12) (acc : Word) (V : Nat)
    (ok : ∀ i ∈ is, slotOK a l i)
    (actual : ∀ i ∈ is, ∀ lit, l i = some lit → lit ∈ c)
    (time : ∀ i ∈ is, ∀ lit, l i = some lit → slotTime s lit ≤ V) :
    let tab := DenseTable.rowWire (DenseRank.sparseKeys s) 0
    ∃ t ≤ (V+2)*is.length+1, ∃ z,
      (rankSlots is).Run (clauseAndRanks a (readyRanks tab acc)) t
        (clauseAndRanks z (readyRanks tab
          (((is.filterMap l).flatMap (rankField s)).reverse++acc))) ∧
      z 0 = a 0 := by
  dsimp only
  let tab := DenseTable.rowWire (DenseRank.sparseKeys s) 0
  induction is generalizing a acc with
  | nil => exact ⟨1,by simp,a,Block.skip_run _,rfl⟩
  | cons i rest ih =>
    obtain ⟨noHit,U⟩ := List.nodup_cons.mp noDup
    have hi := ok i (by simp)
    have ac := fun j hj => actual j (List.mem_cons_of_mem _ hj)
    have lc := fun j hj => time j (List.mem_cons_of_mem _ hj)
    cases e : l i with
    | none =>
      have empty : a (signBank i) = [] := by simpa only [slotOK,e] using hi
      have no : nonempty (clauseBank (signBank i))
          (tops (clauseAndRanks a (readyRanks tab acc))) = false := by
        simp [nonempty,tops,empty]
      have skip := Block.test_no (cond:=nonempty (clauseBank (signBank i))) (yes:=writeRankSlot i)
        no (Block.skip_run (clauseAndRanks a (readyRanks tab acc)))
      obtain ⟨v,hv,z,hs,hz⟩ := ih U a acc (fun j hj => ok j (List.mem_cons_of_mem _ hj)) ac lc
      refine ⟨2+v,?_,z,?_,hz⟩
      · simp only [List.length_cons,Nat.mul_add,Nat.mul_one]
        omega
      · simpa only [rankSlots,List.foldr_cons,List.filterMap_cons,e] using Block.seq_run skip hs
    | some lit =>
      have fields : a (idBank i) = StackHeader.payload lit.index.val ∧ a (signBank i) = [lit.sign] :=
        by simpa only [slotOK,e] using hi
      obtain ⟨u,hu,one⟩ := writeRankSlot_runs s c hc good lit (actual i (by simp) lit e)
        i a acc fields.1 fields.2
      have bound : u ≤ V := (show u ≤ slotTime s lit from hu).trans (time i (by simp) lit e)
      have yes : nonempty (clauseBank (signBank i))
          (tops (clauseAndRanks a (readyRanks tab acc))) = true := by
        simp [nonempty,tops,fields.2]
      have front := Block.test_yes (cond:=nonempty (clauseBank (signBank i)))
        (no:=Block.skip) yes one
      let a' := put (put a (idBank i) []) (signBank i) []
      have ok' (j : Fin 3) (hj : j ∈ rest) : slotOK a' l j :=
        clear_slot_other a l (fun eq => noHit (eq ▸ hj)) (ok j (List.mem_cons_of_mem _ hj))
      obtain ⟨v,hv,z,hs,hz⟩ := ih U a' ((rankField s lit).reverse++acc) ok' ac lc
      refine ⟨u+1+v,?_,z,?_,hz.trans ?_⟩
      · simp only [List.length_cons,Nat.mul_add,Nat.mul_one]
        omega
      · simpa only [rankSlots,List.foldr_cons,List.filterMap_cons,e,List.flatMap_cons,
          List.reverse_append,List.append_assoc,rankField] using Block.seq_run front hs
      · have ds : (0 : Bank 12) ≠ signBank i := by fin_cases i <;> decide
        have dk : (0 : Bank 12) ≠ idBank i := by fin_cases i <;> decide
        exact (put_other _ ds _).trans (put_other _ dk _)

#print axioms rankSlots_runs

end WidthPaper.ReductionComplete.Normalize

