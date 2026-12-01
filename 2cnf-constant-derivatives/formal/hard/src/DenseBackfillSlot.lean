import DenseRankClauseBanks

set_option autoImplicit false

namespace WidthPaper.ReductionComplete.Normalize

open FinalHard.Blocks ReadTwo StackWire

def readyRanks (tab acc : Word) : Store 12 :=
  rankRegisters (fun j => if j = 13 then acc else []) tab []

private theorem cross_ne (a b : Bank 12) : clauseBank a ≠ rankBank b := by
  intro e
  have h := congrArg (fun j : Bank 26 => j.val) e
  have la : a.val < 14 := a.isLt
  change a.val = 14+b.val at h
  omega

private theorem region {j : Bank 26} : (∃ i, clauseBank i = j) ∨ ∃ i, rankBank i = j := by
  by_cases h : j.val < 14
  · exact Or.inl ⟨⟨j.val,h⟩,rfl⟩
  · have bound : j.val < 28 := j.isLt
    exact Or.inr ⟨⟨j.val-14,by omega⟩,Fin.ext (by
      change 14+(j.val-14) = j.val
      omega)⟩

private theorem put_left (a b : Store 12) (i : Bank 12) (w : Word) :
    put (clauseAndRanks a b) (clauseBank i) w = clauseAndRanks (put a i w) b := by
  funext j
  rcases (region (j:=j)) with ⟨p,rfl⟩ | ⟨p,rfl⟩
  · by_cases e : p = i
    · subst p
      simp
    · rw [put_other _ (fun h => e (clauseBank.injective h)),clauseAndRanks_left,
        clauseAndRanks_left,put_other _ e]
  · rw [put_other _ (Ne.symm (cross_ne i p)),clauseAndRanks_right,clauseAndRanks_right]

theorem put_right (a b : Store 12) (i : Bank 12) (w : Word) :
    put (clauseAndRanks a b) (rankBank i) w = clauseAndRanks a (put b i w) := by
  funext j
  rcases (region (j:=j)) with ⟨p,rfl⟩ | ⟨p,rfl⟩
  · rw [put_other _ (cross_ne p i),clauseAndRanks_left,clauseAndRanks_left]
  · by_cases e : p = i
    · subst p
      simp
    · rw [put_other _ (fun h => e (rankBank.injective h)),clauseAndRanks_right,
        clauseAndRanks_right,put_other _ e]

/-- Move the actual raw ID and sign out of one of the three loaded
clause slots and append the signed dense ordinal. The original record
suffix, arity, and other literal slots are preserved. -/
def writeRankSlot (i : Fin 3) : Block 26 :=
  (move (clauseBank (idBank i)) (rankBank 7)).seq
    ((move (rankBank 7) (rankBank 6)).seq
      ((move (clauseBank (signBank i)) (rankBank 9)).seq
        (liftBlock rankBank backfillLiteral)))

theorem writeRankSlot_runs (s : SAT3) (c : List (Literal s.n)) (hc : c ∈ s.clauses)
    (good : CNFTrace.tautological c = false) (lit : Literal s.n) (hl : lit ∈ c)
    (i : Fin 3) (a : Store 12) (acc : Word)
    (id : a (idBank i) = StackHeader.payload lit.index.val)
    (sign : a (signBank i) = [lit.sign]) :
    let K := (Emitter.usedIDs (CanonicalTrace.prune s)).idxOf lit.index
    let tab := DenseTable.rowWire (DenseRank.sparseKeys s) 0
    let key := StackHeader.payload lit.index.val
    ∃ t ≤ 28*(9*tab.length+25*key.length+2*K+36)+33*key.length+43,
      (writeRankSlot i).Run (clauseAndRanks a (readyRanks tab acc)) t
      (clauseAndRanks (put (put a (idBank i) []) (signBank i) [])
        (readyRanks tab ((signedRankField lit.sign K).reverse++acc))) := by
  dsimp only
  let K := (Emitter.usedIDs (CanonicalTrace.prune s)).idxOf lit.index
  let tab := DenseTable.rowWire (DenseRank.sparseKeys s) 0
  let key := StackHeader.payload lit.index.val
  let b := readyRanks tab acc
  let a₁ := put a (idBank i) []
  let a₂ := put a₁ (signBank i) []
  let b₁ := put b 7 key.reverse
  let b₂ := put b 6 key
  let out : Store 12 := put (fun j => if j = 13 then acc else []) 9 [lit.sign]
  have m₁ := move_run (clauseBank (idBank i)) (rankBank 7)
    (Ne.symm (cross_ne _ _)) (clauseAndRanks a b)
  simp only [clauseAndRanks_left,clauseAndRanks_right,id,show b 7 = [] from rfl,
    List.append_nil,put_left,put_right] at m₁
  have m₂ := move_run (rankBank 7) (rankBank 6) (by decide)
    (clauseAndRanks a₁ b₁)
  simp only [clauseAndRanks_right,show b₁ 7 = key.reverse from rfl,
    show b₁ 6 = [] from rfl,List.length_reverse,List.reverse_reverse,List.append_nil,put_right] at m₂
  have eq₂ : put (put b₁ 7 []) 6 key = b₂ := by
    funext j
    fin_cases j <;> rfl
  rw [eq₂] at m₂
  have m₃ := move_run (clauseBank (signBank i)) (rankBank 9)
    (Ne.symm (cross_ne _ _)) (clauseAndRanks a₁ b₂)
  have sg : a₁ (signBank i) = [lit.sign] := by
    have ne : signBank i ≠ idBank i := by fin_cases i <;> decide
    exact (put_other _ ne _).trans sign
  simp only [clauseAndRanks_left,clauseAndRanks_right,sg,show b₂ 9 = [] from rfl,
    List.length_singleton,List.reverse_singleton,List.append_nil,put_left,put_right] at m₃
  have eq₃ : put b₂ 9 [lit.sign] = rankRegisters out tab key := by
    funext j
    fin_cases j <;> rfl
  rw [eq₃] at m₃
  obtain ⟨u,hu,z,run,value,table,scratch,untouched⟩ :=
    backfillLiteral_runs s c hc good lit hl out (by rfl)
  have exactZ : z = readyRanks tab ((signedRankField lit.sign K).reverse++acc) := by
    funext j
    fin_cases j <;> first
      | exact scratch _ (by decide)
      | exact table
      | exact value
      | exact untouched _ (by decide) (by decide)
  rw [exactZ] at run
  have placed := liftRun rankBank (clauseAndRanks a₂ (rankRegisters out tab key)) run
  rw [placed_right,placed_right] at placed
  have go := Block.seq_run m₁ (Block.seq_run m₂ (Block.seq_run m₃ placed))
  refine ⟨3*key.length+1+(3*key.length+1+(4+u)),?_,go⟩
  change u ≤ 28*(9*tab.length+25*key.length+2*K+36)+27*(key.length+1)+10 at hu
  change _ ≤ 28*(9*tab.length+25*key.length+2*K+36)+33*key.length+43
  omega

#print axioms writeRankSlot_runs

end WidthPaper.ReductionComplete.Normalize

