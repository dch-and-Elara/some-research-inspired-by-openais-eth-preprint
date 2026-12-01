import DenseStoredRank

set_option autoImplicit false

namespace WidthPaper.ReductionComplete.Normalize

open FinalHard.Blocks ReadTwo

/-- The backfill byte stream carries the original sign, followed by a
tagged unary ordinal. The original sparse identifier does not occupy
space proportional to its numerical value. -/
def signedRankField (sign : Bool) (i : Nat) : Word :=
  sign :: StackLookup.field (marks i)

private def writeSign : Block 12 := Block.atom fun v j =>
  if j = 13 then .push (v 9 |>.getD false) else .keep

private theorem writeSign_runs (s : Store 12) (b : Bool) (h : (s 9).head? = some b) :
    writeSign.Run s 2 (put s 13 (b::s 13)) := by
  have run := Block.atom_run (k:=12) (fun v j =>
    if j = 13 then .push ((v 9).getD false) else .keep) s
  have shape : update (fun j => if j = 13 then .push ((tops s 9).getD false) else .keep) s =
      put s 13 (b::s 13) := by
    funext j
    by_cases e : j = 13 <;> simp [update,tops,put,e,h,StackOp.apply]
  exact shape ▸ run

/-- With an existing rank table on bank 5 and a sparse ID on bank 6,
append a single signed rank field to the reversed output on bank 13. -/
def writeStoredLiteral : Block 12 :=
  storedLookup.seq (writeSign.seq ((changeOne 1 .pop).seq
    (emitKeyAt 1 13 2 (by decide) (by decide) (by decide))))

theorem writeStoredLiteral_runs (s : SAT3) (c : List (Literal s.n)) (hc : c ∈ s.clauses)
    (good : CNFTrace.tautological c = false) (lit : Literal s.n) (hl : lit ∈ c)
    (outside : Store 12) (sign : outside 9 = [lit.sign]) :
    let K := (Emitter.usedIDs (CanonicalTrace.prune s)).idxOf lit.index
    let tab := DenseTable.rowWire (DenseRank.sparseKeys s) 0
    let key := StackHeader.payload lit.index.val
    ∃ t ≤ 9*tab.length+25*key.length+2*K+36, ∃ z,
      writeStoredLiteral.Run (rankRegisters outside tab key) t z ∧
      z 13 = (signedRankField lit.sign K).reverse++outside 13 ∧
      z 5 = tab ∧ ∀ j : Bank 12, 10 ≤ j.val → j.val ≤ 12 → z j = outside j := by
  dsimp only
  let K := (Emitter.usedIDs (CanonicalTrace.prune s)).idxOf lit.index
  obtain ⟨t,ht,z,run,value,table,keeps⟩ := storedRank_raw s c hc good lit hl outside
  have sg : (z 9).head? = some lit.sign := by
    rw [keeps 9 (by decide),sign]
    rfl
  let p := put z 13 (lit.sign::z 13)
  have wr := writeSign_runs z lit.sign sg
  have rm := changeOne_run 1 .pop p
  let m := put p 1 (marks K)
  have eq : put p 1 (StackOp.pop.apply (p 1)) = m := by
    have h : p 1 = z 1 := rfl
    rw [h,value]
    rfl
  rw [eq] at rm
  have emit := emitKeyAt_runs 1 13 2 (by decide) (by decide) (by decide) m
  have m₁ : m 1 = marks K := put_here ..
  rw [m₁,marks_len] at emit
  refine ⟨t+(2+(2+(2*K+2))),by omega,_,Block.seq_run run (Block.seq_run wr (Block.seq_run rm emit)),?_,?_,?_⟩
  · rw [put_here]
    have acc : m 13 = lit.sign::z 13 := rfl
    rw [acc,keeps 13 (by decide)]
    simp only [signedRankField,List.reverse_cons,List.append_assoc,List.singleton_append]
    rfl
  · exact table
  · intro j lo hi
    have n₁ : j ≠ 1 := fun h => by have e := congrArg Fin.val h; change j.val = 1 at e; omega
    have n₁₃ : j ≠ 13 := fun h => by have e := congrArg Fin.val h; change j.val = 13 at e; omega
    rw [put_other _ n₁₃,put_other _ n₁]
    change put (put z 13 (lit.sign::z 13)) 1 (marks K) j = outside j
    rw [put_other _ n₁,put_other _ n₁₃]
    exact keeps j (by omega)

#print axioms writeStoredLiteral_runs

end WidthPaper.ReductionComplete.Normalize

