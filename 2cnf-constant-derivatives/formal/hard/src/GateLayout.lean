import BagLine

open Finset CNFTrace CNFCompiler CrownCompose

namespace WidthPaper.FinalEmitter

/-- Actual use events are determined solely by the signed rows. An
unused wire has one singleton event after the final clause row. -/
def gateUses {I C : Type} [Fintype C] [DecidableEq I]
    (clause : C → CNFCompiler.Clause I) (row : C ≃ Fin (Fintype.card C))
    (wire : I ≃ Fin n) (v : I) : Finset (Fin (Fintype.card C+n)) := by
  let active := univ.filter fun j : Fin (Fintype.card C+n) =>
    if h : j.val < Fintype.card C then
      decide (v ∈ (clause (row.symm ⟨j.val,h⟩)).image Prod.fst)
    else false
  exact if active.Nonempty then active
    else {⟨Fintype.card C+(wire v).val,by have := (wire v).isLt; omega⟩}

theorem gateUses_nonempty {I C : Type} [Fintype C] [DecidableEq I]
    (clause : C → CNFCompiler.Clause I) (row : C ≃ Fin (Fintype.card C))
    (wire : I ≃ Fin n) (v : I) : (gateUses clause row wire v).Nonempty := by
  unfold gateUses
  dsimp only
  split <;> simp_all

def gateLive {I C : Type} [Fintype I] [Fintype C] [DecidableEq I]
    (clause : C → CNFCompiler.Clause I) (row : C ≃ Fin (Fintype.card C))
    (wire : I ≃ Fin n) (j : Fin (Fintype.card C+n)) : Finset I :=
  univ.filter fun v =>
    (gateUses clause row wire v).min' (gateUses_nonempty clause row wire v) ≤ j ∧
    j ≤ (gateUses clause row wire v).max' (gateUses_nonempty clause row wire v)

def clauseHost {C : Type} [Fintype C] (row : C ≃ Fin (Fintype.card C)) (c : C) :
    Fin (Fintype.card C+n) := (row c).castAdd n

theorem gateUses_host {I C : Type} [Fintype C] [DecidableEq I]
    (clause : C → CNFCompiler.Clause I) (row : C ≃ Fin (Fintype.card C)) (wire : I ≃ Fin n)
    (c : C) {l : I × Bool} (hl : l ∈ clause c) :
    clauseHost (n := n) row c ∈ gateUses clause row wire l.1 := by
  unfold gateUses
  dsimp only
  have h : clauseHost (n := n) row c ∈
      (univ : Finset (Fin (Fintype.card C+n))).filter (fun j =>
        if h : j.val < Fintype.card C then
          decide (l.1 ∈ (clause (row.symm ⟨j.val,h⟩)).image Prod.fst)
        else false) := by
    apply mem_filter.mpr
    refine ⟨mem_univ _,?_⟩
    change (if hc : (row c).val < Fintype.card C then
      decide (l.1 ∈ (clause (row.symm ⟨(row c).val,hc⟩)).image Prod.fst) else false) = true
    rw [dif_pos (row c).isLt]
    apply decide_eq_true
    exact mem_image.mpr ⟨l,by simpa using hl,rfl⟩
  rw [if_pos ⟨_,h⟩]
  exact h

noncomputable def gateLine {I C : Type} [Fintype I] [Fintype C] [DecidableEq I]
    (clause : C → CNFCompiler.Clause I) (row : C ≃ Fin (Fintype.card C))
    (wire : I ≃ Fin n) : BagLine (positiveEdges clause) := by
  classical
  let live := gateLive clause row wire
  let host := clauseHost (n := n) row
  have hv (v : I) : ∃ i, v ∈ live i := by
    let s := gateUses clause row wire v
    let h := gateUses_nonempty clause row wire v
    refine ⟨s.min' h,?_⟩
    apply mem_filter.mpr
    exact ⟨mem_univ _, le_rfl, Finset.min'_le_max' s h⟩
  have hi (v : I) (i j k : Fin (Fintype.card C+n)) :
      i ≤ j → j ≤ k → v ∈ live i → v ∈ live k → v ∈ live j := by
    simp only [live,gateLive,mem_filter,mem_univ,true_and]
    intro hij hjk h₁ h₂
    exact ⟨h₁.1.trans hij,hjk.trans h₂.2⟩
  have hc (c : C) (l : I × Bool) (hl : l ∈ clause c) : l.1 ∈ live (host c) := by
    have hm := gateUses_host clause row wire c hl
    simp only [live,gateLive,mem_filter,mem_univ,true_and]
    exact ⟨Finset.min'_le _ _ hm,Finset.le_max' _ _ hm⟩
  refine ⟨Fintype.card C+n,CNFLayout.compilerBags live host,
    CNFLayout.compiler_bags_cover clause live host hv hi hc,3*Fintype.card I+3,?_⟩
  intro i
  have inj : Function.Injective host := by
    intro a b h
    apply row.injective
    exact Fin.ext (congrArg (fun t : Fin (Fintype.card C+n) => t.val) h)
  exact (CNFLayout.compiler_bags_card live host inj i).trans (by
    have hh := card_le_univ (live i)
    omega)

noncomputable def netLine {I : Type} [Fintype I] [DecidableEq I] (c : Checked I)
    (rank : I → Nat) : BagLine (positiveEdges (gateCNF c.gates c.out)) :=
  gateLine (gateCNF c.gates c.out) (orderByKey (gateClauseRank c))
    (orderByKey (Sum.elim rank (fun j => Fintype.card I+j.val)))

noncomputable def normalLine {I : Type} [Fintype I] [DecidableEq I] (c : Checked I)
    (rank : I → Nat) (order : Helpers c ≃ Fin (FirstCount c)) :
    BagLine (normalGraph c order) :=
  ((netLine c rank).join (pathLine (padCount _))).rename (CNFTrace.layout c order)

end WidthPaper.FinalEmitter
