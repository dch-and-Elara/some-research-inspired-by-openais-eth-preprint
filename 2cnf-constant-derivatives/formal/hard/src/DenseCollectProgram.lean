import DenseCollectLoop
import DensePrunedKeysSpec

set_option autoImplicit false

namespace WidthPaper.ReductionComplete.Normalize

open FinalHard.Blocks ReadTwo

def collectProgram : Program := .primitive (collect.seq (move 13 1)).machine

theorem selected_le {n : Nat} (cs : List (List (Literal n))) :
    (cs.flatMap selected).length ≤ (DenseInput.records cs).length := by
  have lit (ls : List (Literal n)) : (ls.flatMap recordKey).length ≤
      (ls.flatMap DenseInput.literalRecord).length := by
    induction ls with
    | nil => simp
    | cons a as ih =>
      simp only [List.flatMap_cons,List.length_append,DenseInput.literalRecord,List.length_cons,recordKey]
      omega
  induction cs with
  | nil => exact le_rfl
  | cons c rest ih =>
    have h := lit c
    cases e : CNFTrace.tautological c <;>
      simp only [selected,e,Bool.false_eq_true,if_false,if_true,List.flatMap_cons,
        List.length_append,DenseInput.records,DenseInput.clauseRecord,List.length_nil] at * <;> omega

theorem collectProgram_runs {n : Nat} (cs : List (List (Literal n))) (cap : ∀ c ∈ cs, c.length ≤ 3) :
    ∃ t ≤ 4003*(DenseInput.records cs).length+2,
      collectProgram.Runs (DenseInput.records cs) t (cs.flatMap selected) := by
  obtain ⟨t,ht,h⟩ := collect_runs cs cap []
  simp only [List.append_nil] at h
  let W := cs.flatMap selected
  let mid := clauseState [] W.reverse
  have write := move_run (k:=12) 13 1 (by decide) mid
  have key : mid 13 = W.reverse := rfl
  have empty : mid 1 = [] := rfl
  rw [key,empty,List.length_reverse,List.reverse_reverse,List.append_nil] at write
  have run := Block.seq_run h write
  let B := collect.seq (move 13 1)
  have init : B.machine.initial (DenseInput.records cs) =
      ⟨B.entry,clauseState (DenseInput.records cs) []⟩ := by
    unfold Machine.initial
    apply congrArg (fun st : Store 12 => (⟨B.entry,st⟩ : Frame B.machine))
    funext j
    fin_cases j <;> rfl
  refine ⟨t+(3*W.length+1),?_,.primitive ?_⟩
  · have fit : W.length ≤ (DenseInput.records cs).length := selected_le cs
    omega
  · change B.machine.Runs (B.machine.initial (DenseInput.records cs)) _ W
    rw [init]
    simpa only [put_here] using run.physical

def sourceCollect : Program := DenseInput.program.then collectProgram

/-- The raw-word theorem pays for the entire physical scan and all
conflict comparisons. Its output still permits duplicate keys. -/
theorem sourceCollect_runs (s : SAT3) :
    ∃ t ≤ 4027*s.word.length+43,
      sourceCollect.Runs s.word t (s.clauses.flatMap selected) := by
  obtain ⟨a,ha,first⟩ := DenseInput.encoded_runs s
  obtain ⟨b,hb,second⟩ := collectProgram_runs s.clauses s.sizeClause
  have wire := DenseInput.records_length s.clauses
  have eq : s.word.length = (natWord s.n).length+(natWord s.clauses.length).length+
      (s.clauses.flatMap (listWord literalWord)).length := by
    simp [SAT3.word,listWord,Nat.add_assoc]
  exact ⟨a+1+b,by omega,.then first second⟩

#print axioms collectProgram_runs
#print axioms sourceCollect_runs

end WidthPaper.ReductionComplete.Normalize

