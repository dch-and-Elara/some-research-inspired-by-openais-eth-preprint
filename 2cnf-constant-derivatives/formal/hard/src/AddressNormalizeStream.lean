import AddressNormalizeRecord

set_option autoImplicit false

namespace WidthPaper.ReductionComplete.Normalize

open FinalHard.Blocks ReadTwo StackWire

def normalizeRankedRecord : Block 12 :=
  readClause.seq ((compareList comparisonPairs).seq (writeNormalizedClause.seq (clearSlots scratch)))

def normalizeRankedStream : Block 12 := Block.loop (nonempty 0) normalizeRankedRecord

private theorem jointView (c : List RankedLiteral) (raw tail acc : Word) :
    let s := rankLoaded (clauseState raw acc) c tail
    slotView c s ∧ s 0 = tail ∧ s 2 = [c.length % 2 == 1] ∧
      s 13 = (c.length / 2 == 1)::acc ∧ s 7 = [] ∧ s 10 = [] ∧ s 11 = [] ∧ s 12 = [] := by
  let s := rankLoaded (clauseState raw acc) c tail
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro i
    rcases c with _ | ⟨a,_ | ⟨b,_ | ⟨d,ds⟩⟩⟩ <;> fin_cases i <;>
      simp [slotLiteral,rankLoaded,rankFilled,afterHeader,clauseState,put,signBank,idBank]
  all_goals
    rcases c with _ | ⟨a,_ | ⟨b,_ | ⟨d,ds⟩⟩⟩ <;> rfl

private theorem scratchSpace (a : Store 12) (cost : Nat)
    (h : ∀ j ∈ scratch, (a j).length ≤ cost) :
    (scratch.map fun j => (a j).length).sum ≤ 12*cost := by
  have sum (indices : List (Bank 12)) (bound : ∀ j ∈ indices, (a j).length ≤ cost) :
      (indices.map fun j => (a j).length).sum ≤ indices.length*cost := by
    induction indices with
    | nil => simp
    | cons j rest ih =>
      have x := bound j List.mem_cons_self
      have y := ih (fun i hi => bound i (List.mem_cons_of_mem _ hi))
      simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.add_mul,Nat.one_mul]
      omega
  exact sum scratch h

private theorem cleanState (s : Store 12) : clearState s scratch = clauseState (s 0) (s 13) := by
  funext j
  fin_cases j <;> rfl

theorem normalizeRankedRecord_runs (c : List RankedLiteral) (cap : c.length ≤ 3)
    (tail acc : Word) (U : Nat) (limit : ∀ l ∈ c, l.2 ≤ U) :
    ∃ t ≤ 200*(rankedClauseWord c).length+1400*U+5600,
      normalizeRankedRecord.Run (clauseState (rankedClauseWord c++tail) acc) t
        (clauseState tail ((rankedClauseWord (canonicalLits c)).reverse++acc)) := by
  let raw := rankedClauseWord c ++ tail
  let start := clauseState raw acc
  let loaded := rankLoaded start c tail
  let flagged := put loaded 12 (comparisonFlags c)
  obtain ⟨a,ha,h₁⟩ := readRankedClause_runs start c cap tail rfl rfl
  obtain ⟨view,src,lo,hi,z₇,z₁₀,z₁₁,z₁₂⟩ := jointView c raw tail acc
  obtain ⟨b,hb,h₂⟩ := compareList_runs comparisonPairs c loaded view z₁₀ z₁₁ U limit
  have h₂' : (compareList comparisonPairs).Run loaded b flagged := by
    simpa only [flagged,show loaded 12 = [] from z₁₂,List.append_nil] using h₂
  have lengthBound : b ≤ (2*U+16)*6+1 := hb
  have view' : slotView c flagged := by intro j; fin_cases j <;> exact view _
  obtain ⟨d,hd,h₃⟩ := writeNormalizedClause_runs c cap flagged view' (put_here ..)
    acc hi lo z₇ z₁₁ U limit
  let final := put (put flagged 12 []) 13 ((rankedClauseWord (canonicalLits c)).reverse++acc)
  have final0 : final 0 = tail := src
  have final13 : final 13 = (rankedClauseWord (canonicalLits c)).reverse++acc := put_here ..
  have partialRun := Block.seq_run h₁ (Block.seq_run h₂' h₃)
  have fit (j : Bank 12) (hj : j ∈ scratch) : (final j).length ≤ a+(b+d) := by
    have g := grow_on_bank partialRun j
    have ne : start j = [] := by
      fin_cases j <;> first | rfl | exact False.elim ((by decide : _ ∉ scratch) hj)
    change (final j).length ≤ (start j).length+(a+(b+d)) at g
    simpa only [ne,List.length_nil,Nat.zero_add] using g
  obtain ⟨e,he,rest⟩ := clearSlots_runs scratch final
  rw [cleanState,final0,final13] at rest
  have total := scratchSpace final (a+(b+d)) fit
  change e ≤ 3*(scratch.map fun j => (final j).length).sum+12+1 at he
  refine ⟨a+(b+(d+e)),?_,Block.seq_run h₁ (Block.seq_run h₂' (Block.seq_run h₃ rest))⟩
  omega

def rankRowsWord (cs : List (List RankedLiteral)) : Word := cs.flatMap rankedClauseWord

private theorem row_nonempty (c : List RankedLiteral) : 1 ≤ (rankedClauseWord c).length := by
  simp [rankedClauseWord,DenseInput.arityBits]

theorem normalizeRankedStream_runs (cs : List (List RankedLiteral))
    (cap : ∀ c ∈ cs, c.length ≤ 3) (acc : Word)
    (U : Nat) (limit : ∀ c ∈ cs, ∀ l ∈ c, l.2 ≤ U) :
    ∃ t ≤ (200+1400*U+5601)*(rankRowsWord cs).length+1,
      normalizeRankedStream.Run (clauseState (rankRowsWord cs) acc) t
        (clauseState [] (((cs.map canonicalLits).flatMap rankedClauseWord).reverse++acc)) := by
  induction cs generalizing acc with
  | nil => exact ⟨1,by simp [rankRowsWord],Block.loop_done rfl⟩
  | cons c cs ih =>
    obtain ⟨a,ha,first⟩ := normalizeRankedRecord_runs c (cap c List.mem_cons_self)
      (rankRowsWord cs) acc U (limit c List.mem_cons_self)
    obtain ⟨b,hb,later⟩ := ih (fun x hx => cap x (List.mem_cons_of_mem _ hx))
      ((rankedClauseWord (canonicalLits c)).reverse++acc)
      (fun x hx => limit x (List.mem_cons_of_mem _ hx))
    have positive : nonempty 0 (tops (clauseState (rankedClauseWord c++rankRowsWord cs) acc)) = true := rfl
    have run := Block.loop_step positive first later
    refine ⟨a+b+1,?_,?_⟩
    · have nonempty := row_nonempty c
      have bound := Nat.le_mul_of_pos_right (1400*U+5601) (by omega : 0 < (rankedClauseWord c).length)
      have aBound : a+1 ≤ (200+1400*U+5601)*(rankedClauseWord c).length := by
        rw [show 200+1400*U+5601 = 200+(1400*U+5601) by omega,Nat.add_mul]
        omega
      change b ≤ (200+1400*U+5601)*(cs.flatMap rankedClauseWord).length+1 at hb
      simp only [rankRowsWord,List.flatMap_cons,List.length_append,Nat.mul_add]
      omega
    · simpa only [rankRowsWord,List.flatMap_cons,List.map_cons,List.reverse_append,List.append_assoc] using run

#print axioms normalizeRankedRecord_runs
#print axioms normalizeRankedStream_runs

end WidthPaper.ReductionComplete.Normalize

