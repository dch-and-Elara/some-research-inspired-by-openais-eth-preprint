import DenseClauseClassify

set_option autoImplicit false

namespace WidthPaper.ReductionComplete.Normalize

open FinalHard.Blocks ReadTwo

/-- Append the classifier result to an independent bank. -/
def verdictWriter : Block 12 := Block.atom fun v j =>
  if j = 13 then .push (v 1 == some true) else .keep

theorem verdictWriter_runs (s : Store 12) (result : Bool) (h : (tops s 1 == some true) = result) :
    verdictWriter.Run s 2 (put s 13 (result::s 13)) := by
  have run := Block.atom_run (k:=12) (fun v j =>
    if j = 13 then .push (v 1 == some true) else .keep) s
  have e : update (fun j => if j = 13 then .push (tops s 1 == some true) else .keep) s =
      put s 13 (result::s 13) := by
    funext j
    by_cases r : j = 13 <;> simp [update,put,r,h,StackOp.apply]
  exact e ▸ run

def clauseVerdict : Block 12 := classifyClause.seq ((changeOne 13 .pop).seq verdictWriter)

theorem clauseVerdict_runs {n : Nat} (c : List (Literal n)) (cap : c.length ≤ 3)
    (rest acc : Word) :
    let raw := DenseInput.clauseRecord c ++ rest
    ∃ t ≤ 17*(DenseInput.clauseRecord c).length+55,
      ∃ out, clauseVerdict.Run (clauseState raw acc) t out ∧
        out 0 = rest ∧ out 13 = (CNFTrace.tautological c :: acc) := by
  dsimp only
  obtain ⟨t,ht,buf,hr,hb,keep⟩ := classifyClause_runs c cap rest acc
  have e0 := keep 0 (by decide)
  have e13 := keep 13 (by decide)
  have scratch0 : loadedClause (clauseState (DenseInput.clauseRecord c++rest) acc) c rest 0 = rest := by
    rcases c with _ | ⟨a,_ | ⟨b,_ | ⟨d,tail⟩⟩⟩ <;> rfl
  have scratch13 : loadedClause (clauseState (DenseInput.clauseRecord c++rest) acc) c rest 13 =
      (c.length/2 == 1)::acc := by
    rcases c with _ | ⟨a,_ | ⟨b,_ | ⟨d,tail⟩⟩⟩ <;>
      simp [loadedClause,filled,afterHeader,clauseState,put,idBank,signBank]
  let mid := put buf 13 (StackOp.pop.apply (buf 13))
  have vp := changeOne_run 13 .pop buf
  have hm : (tops mid 1 == some true) = CNFTrace.tautological c := hb
  have assign : mid 13 = acc := by simp [mid,e13,scratch13,StackOp.apply]
  have endRun := Block.seq_run hr (Block.seq_run vp (verdictWriter_runs mid _ hm))
  refine ⟨t+4,by omega,_,endRun,?_,?_⟩
  · exact e0.trans scratch0
  · rw [put_here,assign]

#print axioms clauseVerdict_runs

end WidthPaper.ReductionComplete.Normalize

