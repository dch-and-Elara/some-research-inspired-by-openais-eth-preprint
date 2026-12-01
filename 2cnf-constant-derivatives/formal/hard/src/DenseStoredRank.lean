import DenseStoredLookup
import DensePrunedKeysSpec

set_option autoImplicit false

namespace WidthPaper.ReductionComplete.Normalize

open ReadTwo FinalHard.Blocks

private theorem lookup_rank (keys : List Word) (key : Word) (h : key ∈ keys) (j : Nat) :
    StackLookup.lookup key (DenseTable.rows keys j) = some (marks (j+keys.idxOf key)) := by
  induction keys generalizing j with
  | nil => simp at h
  | cons a tail ih =>
    by_cases e : key = a
    · subst a
      simp [StackLookup.lookup,DenseTable.rows]
    · have flag : (a == key) = false := beq_eq_false_iff_ne.mpr (Ne.symm e)
      have present := (List.mem_cons.mp h).resolve_left e
      simp only [StackLookup.lookup,DenseTable.rows,if_neg e,List.idxOf_cons,flag,Bool.cond_false]
      rw [ih present]
      congr 2
      omega

/-- Every literal in an original non-tautological clause has a row, even
when its clause has not yet been sorted and may contain duplicates. -/
theorem storedRank_raw (s : SAT3) (c : List (Literal s.n)) (hc : c ∈ s.clauses)
    (good : CNFTrace.tautological c = false) (lit : Literal s.n) (hl : lit ∈ c)
    (outside : Store 12) :
    let tab := DenseTable.rowWire (DenseRank.sparseKeys s) 0
    let key := StackHeader.payload lit.index.val
    ∃ t ≤ 9*tab.length+25*key.length+30, ∃ z,
      storedLookup.Run (rankRegisters outside tab key) t z ∧
      z 1 = true::marks ((Emitter.usedIDs (CanonicalTrace.prune s)).idxOf lit.index) ∧
      z 5 = tab ∧ ∀ j : Bank 12, 9 ≤ j.val → z j = outside j := by
  dsimp only
  let p := CanonicalTrace.prune s
  let keyOf : Fin p.n → Word := fun i => StackHeader.payload i.val
  have src : lit.index ∈ sourceKeys s.clauses := by
    apply List.mem_flatMap.mpr
    exact ⟨c,List.mem_filter.mpr ⟨hc,by simp [good]⟩,List.mem_map_of_mem hl⟩
  have listed : lit.index ∈ Emitter.usedIDs p := (sourceKeys_mem s _).mp src
  have within : keyOf lit.index ∈ DenseRank.sparseKeys s := List.mem_map_of_mem listed
  have inj : Function.Injective keyOf := fun _ _ e => Fin.ext (DenseRank.payload_inj e)
  have idx := DenseRank.idxOf_map keyOf inj (Emitter.usedIDs p) lit.index
  have find := lookup_rank _ _ within 0
  change StackLookup.lookup (keyOf lit.index) (DenseTable.rows (DenseRank.sparseKeys s) 0) =
      some (marks (0+((Emitter.usedIDs p).map keyOf).idxOf (keyOf lit.index))) at find
  rw [idx,Nat.zero_add] at find
  obtain ⟨t,ht,z,run,value,table,other⟩ :=
    storedLookup_runs outside (keyOf lit.index) (DenseTable.rows (DenseRank.sparseKeys s) 0)
  rw [find] at value
  exact ⟨t,ht,z,run,value,table,other⟩

#print axioms storedRank_raw

end WidthPaper.ReductionComplete.Normalize

