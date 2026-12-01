import ClauseList

namespace CNFTrace

open CrownCompose CNFCompiler

noncomputable def baseKeyLimit {I : Type} [Fintype I] [DecidableEq I] (c : Checked I) : Nat :=
  3 * (Fintype.card I + c.table.length + 4*c.table.length + 1) +
    padCount (Fintype.card (GateHidden c))

noncomputable def normalKey {I : Type} [Fintype I] [DecidableEq I] (c : Checked I)
    (publicRank : I → Nat) : NormalVertex c → Nat
  | .inl h => physicalKey c publicRank (rawPrivate c ((physicalHelperOrder c publicRank).symm h))
  | .inr v => physicalKey c publicRank (rawPublic c v)

def rectangleKey {m : Nat} : Rect m → Nat
  | none => 0
  | some (j,b) => 1 + 2*j.val + bitRank b

def slotKey {m : Nat} (p : Slots m) : Nat := 3 * rectangleKey p.1 + p.2.val

noncomputable def slotLimit (m : Nat) : Nat := 3 * (1 + 2 * Nat.clog 2 m)

noncomputable def firstKey {I : Type} [Fintype I] [DecidableEq I] (c : Checked I)
    (publicRank : I → Nat) (pathSize : Nat) : Vert (FirstCount c) (I ⊕ Fin pathSize) → Nat
  | .inl (.inl i) => baseKeyLimit c + pathSize + i.val
  | .inl (.inr (.inl j)) => normalKey c publicRank (.inl j)
  | .inl (.inr (.inr (.inl x))) => normalKey c publicRank (.inr x)
  | .inl (.inr (.inr (.inr p))) => baseKeyLimit c + p.val
  | .inr q => baseKeyLimit c + pathSize + FirstCount c + slotKey q

noncomputable def firstKeyLimit {I : Type} [Fintype I] [DecidableEq I]
    (c : Checked I) (pathSize : Nat) : Nat :=
  baseKeyLimit c + pathSize + FirstCount c + slotLimit (FirstCount c)

noncomputable def hardKey (s : WidthPaper.SAT3) (zero : Bool) (h : live s) :
    (hardOutput s zero h).Vertex → Nat := by
  cases zero
  · let c := OneChecked s h
    change (OuterOld (FirstCount c) (_ ⊕ Fin 1) ⊕ Slots (FirstCount c)) → Nat
    exact fun
      | .inl (.inl v) => firstKey c publicRankOne 1 v
      | .inl (.inr d) => firstKeyLimit c 1 + d.val
      | .inr z => firstKeyLimit c 1 + 1 + slotKey z
  · let c := ZeroChecked s h
    change EmittedZeroVertex s h → Nat
    exact fun
      | .inl (.inl v) => firstKey c publicRankZero (3*s.n+1) v
      | .inl (.inr j) => firstKeyLimit c (3*s.n+1) + j.val
      | .inr z => firstKeyLimit c (3*s.n+1) + (3 * zeroFirstBudget s h+1) + slotKey z

noncomputable def outputKey (s : WidthPaper.SAT3) (zero : Bool) :
    (compile s zero).Vertex → Nat := by
  unfold compile
  split
  · cases zero <;> exact Fin.val
  · split
    · rename_i h
      exact hardKey s zero h
    · cases zero <;> exact Fin.val

noncomputable def numberOutput (s : WidthPaper.SAT3) (zero : Bool) :
    (compile s zero).Vertex ≃ Fin ((compile s zero).finite.elems.card) :=
  @orderByKey _ (compile s zero).finite (outputKey s zero)

noncomputable def emitList (s : WidthPaper.SAT3) (zero : Bool) :=
  emittedClauses s zero (numberOutput s zero)

theorem emitList_correct (s : WidthPaper.SAT3) (zero : Bool) :
    Crown.BoundedDerivative (Crown.truth ((emitList s zero).toFinset))
      (compile s zero).target (compile s zero).threshold ↔ s.yes :=
  emittedClauses_correct s zero (numberOutput s zero)

theorem emitList_one_iff (s : WidthPaper.SAT3) :
    Crown.BoundedDerivative (Crown.truth ((emitList s false).toFinset)) 1
      (compile s false).threshold ↔ s.yes := by
  simpa only [compile_target, Bool.false_eq_true, if_false] using emitList_correct s false

theorem emitList_zero_iff (s : WidthPaper.SAT3) :
    Crown.BoundedDerivative (Crown.truth ((emitList s true).toFinset)) 0
      (compile s true).threshold ↔ s.yes := by
  simpa only [compile_target, if_true] using emitList_correct s true

theorem emitList_distinct (s : WidthPaper.SAT3) (zero : Bool) :
    Crown.DistinctEdges (emitList s zero).toFinset := by
  rw [emitList,emittedClauses,orderedClauseList_graph]
  intro p hp he
  obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hp
  have hn := relabel_distinct (numberOutput s zero).toEmbedding
    (compile s zero).clauses (compile_distinct s zero) q hq
  unfold orient at he
  split at he
  · exact hn he
  · exact hn he.symm


end CNFTrace
