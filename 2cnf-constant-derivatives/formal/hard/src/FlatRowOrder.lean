import FallbackNumbering
import RowRanks

open CNFTrace CNFCompiler Finset

namespace WidthPaper.FinalEmitter

noncomputable def typedGateRows {I : Type} [DecidableEq I] (c : Checked I) (j : Fin c.table.length) :
    List (GateClauseIndex c.gates) :=
  (List.finRange (rowCount (c.gates j))).map fun i => .inl ⟨j,(rowRankEquiv (c.gates j)).symm i⟩

noncomputable def typedRowList {I : Type} [DecidableEq I] (c : Checked I) :
    List (GateClauseIndex c.gates) :=
  (List.finRange c.table.length).flatMap (typedGateRows c) ++ [.inr ()]

private theorem typedGateRows_exhausts {I : Type} [DecidableEq I] (c : Checked I)
    (j : Fin c.table.length) (r : GateRow (c.gates j)) :
    Sum.inl ⟨j,r⟩ ∈ typedGateRows c j :=
  List.mem_map.mpr ⟨rowRankEquiv (c.gates j) r,List.mem_finRange _,by simp⟩

private theorem typedGateRows_key {I : Type} [DecidableEq I] (c : Checked I)
    (j : Fin c.table.length) (i : Fin (rowCount (c.gates j))) :
    gateClauseRank c (.inl ⟨j,(rowRankEquiv (c.gates j)).symm i⟩) = 4*j.val+i.val := by
  change 4*j.val+rowRank (c.gates j) ((rowRankEquiv (c.gates j)).symm i) = _
  rw [← rowRankEquiv_val,Equiv.apply_symm_apply]

theorem typedRowList_sorted {I : Type} [DecidableEq I] (c : Checked I) :
    (typedRowList c).Sorted (fun r s => gateClauseRank c r < gateClauseRank c s) := by
  unfold typedRowList
  apply List.pairwise_append.mpr
  refine ⟨?_,List.pairwise_singleton _ _,?_⟩
  · apply List.pairwise_flatMap.mpr
    refine ⟨?_,?_⟩
    · intro j _
      unfold typedGateRows
      apply List.pairwise_map.mpr
      apply (List.pairwise_lt_finRange _).imp
      intro u v huv
      rw [typedGateRows_key,typedGateRows_key]
      exact Nat.add_lt_add_left huv _
    · apply (List.pairwise_lt_finRange _).imp
      intro a b hab x hx y hy
      unfold typedGateRows at hx hy
      obtain ⟨u,_,rfl⟩ := List.mem_map.mp hx
      obtain ⟨v,_,rfl⟩ := List.mem_map.mp hy
      have hu := rowRank_lt_four (c.gates a) ((rowRankEquiv (c.gates a)).symm u)
      rw [← rowRankEquiv_val,Equiv.apply_symm_apply] at hu
      rw [typedGateRows_key,typedGateRows_key]
      change a.val < b.val at hab
      omega
  · intro r hr s hs
    obtain ⟨j,_,hr'⟩ := List.mem_flatMap.mp hr
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hr'
    obtain rfl := List.mem_singleton.mp hs
    have hi : i.val < 4 := by
      have hx := rowRank_lt_four (c.gates j) ((rowRankEquiv (c.gates j)).symm i)
      rw [← rowRankEquiv_val,Equiv.apply_symm_apply] at hx
      exact hx
    have hj := j.isLt
    rw [typedGateRows_key]
    change 4*j.val+i.val < 4*c.table.length
    omega

theorem typedRowList_all {I : Type} [DecidableEq I] (c : Checked I) (r : GateClauseIndex c.gates) :
    r ∈ typedRowList c := by
  rcases r with ⟨j,r⟩ | ⟨⟩
  · exact List.mem_append_left _ (List.mem_flatMap.mpr
      ⟨j,List.mem_finRange _,typedGateRows_exhausts c j r⟩)
  · exact List.mem_append_right _ (List.mem_cons_self ..)

noncomputable def typedRowEquiv {I : Type} [DecidableEq I] (c : Checked I) :
    GateClauseIndex c.gates ≃ Fin (typedRowList c).length :=
  (Equiv.ofBijective (typedRowList c).get
    ⟨List.nodup_iff_injective_get.mp ((typedRowList_sorted c).imp (fun h he => by
      rw [he] at h
      exact Nat.lt_irrefl _ h)),
      fun r => List.mem_iff_get.mp (typedRowList_all c r)⟩).symm

theorem compact_row_index {I : Type} [DecidableEq I] (c : Checked I)
    (r : GateClauseIndex c.gates) :
    (orderByKey (gateClauseRank c) r).val = (typedRowEquiv c r).val := by
  apply orderByKey_eq_of_strict
  intro a b hab
  exact (typedRowList_sorted c).rel_get_of_lt hab

#print axioms compact_row_index

end WidthPaper.FinalEmitter
