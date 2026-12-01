import DenseCollectProgram
import DenseSortReplay

set_option autoImplicit false

namespace WidthPaper.ReductionComplete.Normalize

open ReadTwo

/-- Put exactly the surviving sparse keys on the dictionary channel.
All pruning, key writes, ordering and duplicate removal are programs
over the physical binary stack alphabet. -/
def dictionaryProgram : Program := sourceCollect.then sortKeysProgram

private theorem selected_wire {n : Nat} (cs : List (List (Literal n))) :
    cs.flatMap selected = numericKeys ((sourceKeys cs).map Fin.val) := by
  induction cs with
  | nil => rfl
  | cons c tail ih =>
    rw [List.flatMap_cons,ih]
    cases h : CNFTrace.tautological c
    · simp only [sourceKeys,List.filter_cons,h,Bool.not_false,if_true,List.flatMap_cons,
        List.map_append,numericKeys,List.flatMap_append,List.flatMap_map,Function.comp_def]
      simp [selected,h]
      rfl
    · simp [selected,sourceKeys,h]

private theorem sort_cost_mono (a b : Nat) (h : a ≤ b) :
    (sortStepCost a a+1)*a+6*a+6*(a*(2*a+1))+5 ≤
      (sortStepCost b b+1)*b+6*b+6*(b*(2*b+1))+5 := by
  unfold sortStepCost
  gcongr

/-- For every legal SAT3 word, the raw-input machine returns the exact
canonical sparse dictionary with a polynomial transition bound in
the original word length. No bound on the declared universe is used. -/
theorem canonical_dictionary_runs (s : SAT3) :
    let L := s.word.length
    ∃ t ≤ 4033*L+49+(sortStepCost L L+1)*L+6*(L*(2*L+1)),
      dictionaryProgram.Runs s.word t (DenseTable.keyWire (DenseRank.sparseKeys s)) := by
  dsimp only
  let keys := (sourceKeys s.clauses).map Fin.val
  obtain ⟨a,ha,first⟩ := sourceCollect_runs s
  rw [selected_wire] at first
  obtain ⟨b,hb,second⟩ := sortKeysProgram_runs keys
  rw [show numericKeys (sortedIDs keys) =
    DenseTable.keyWire (DenseRank.sparseKeys s) from sortedIDs_wire s] at second
  have size : (numericKeys keys).length ≤ s.word.length := by
    rw [← selected_wire]
    have kept := selected_le s.clauses
    have wire := DenseInput.records_length s.clauses
    have eq : s.word.length = (natWord s.n).length+(natWord s.clauses.length).length+
        (s.clauses.flatMap (listWord literalWord)).length := by
      simp [SAT3.word,listWord,Nat.add_assoc]
    omega
  have mono := sort_cost_mono _ _ size
  refine ⟨a+1+b,?_,.then first second⟩
  omega

#print axioms canonical_dictionary_runs

end WidthPaper.ReductionComplete.Normalize

