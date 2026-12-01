import FiniteGateRows
import Mathlib.Logic.Equiv.Fin.Basic

open CNFTrace CNFCompiler Finset

namespace WidthPaper.FinalEmitter

noncomputable def finiteRowNumber {I : Type} [DecidableEq I] (c : Checked I)
    {k : Nat} (h : (typedRowList c).length = k) : GateClauseIndex c.gates ≃ Fin k :=
  (typedRowEquiv c).trans (finCongr h)

noncomputable def numericSiteNumber {I : Type} [Fintype I] [DecidableEq I] (c : Checked I)
    (rank : I → Nat) (m : Nat) (hi : Function.Injective rank) (hm : ∀ v, rank v < m)
    (hc : Fintype.card I = m) {k : Nat} (hk : (typedRowList c).length = k) :
    GateVertex c ≃ Fin (3*(m+c.table.length+k)) :=
  (Equiv.prodCongr
    ((Equiv.sumCongr (typedWireEquiv rank m _ hi hm hc) (finiteRowNumber c hk)).trans finSumFinEquiv)
    (Equiv.refl (Fin 3))).trans
    (finProdFinEquiv.trans (finCongr (Nat.mul_comm _ _)))

theorem numericWireSite {I : Type} [Fintype I] [DecidableEq I] (c : Checked I)
    (rank : I → Nat) (m : Nat) (hi : Function.Injective rank) (hm : ∀ v, rank v < m)
    (hc : Fintype.card I = m) {k : Nat} (hk : (typedRowList c).length = k)
    (v : I ⊕ Fin c.table.length) (j : Fin 3) :
    (numericSiteNumber c rank m hi hm hc hk (.inl v,j)).val = 3*typedNumber rank m v+j.val := by
  change j.val+3*typedNumber rank m v = _
  omega

theorem numericRowSite {I : Type} [Fintype I] [DecidableEq I] (c : Checked I)
    (rank : I → Nat) (m : Nat) (hi : Function.Injective rank) (hm : ∀ v, rank v < m)
    (hc : Fintype.card I = m) {k : Nat} (hk : (typedRowList c).length = k)
    (r : GateClauseIndex c.gates) (j : Fin 3) :
    (numericSiteNumber c rank m hi hm hc hk (.inr r,j)).val =
      3*(m+c.table.length+(orderByKey (gateClauseRank c) r).val)+j.val := by
  rw [compact_row_index]
  change j.val+3*(m+c.table.length+(typedRowEquiv c r).val) = _
  omega

theorem finite_row_at {I : Type} [DecidableEq I] (c : Checked I) (rank : I → Nat)
    (m : Nat) (F : Emitter.WireCNF (m+c.table.length))
    (h : F.map (fun lits => (lits.map Emitter.rawLiteral).toFinset) =
      (typedRowList c).map (numberedClause c rank m))
    (k : (typedRowList c).length = F.length) (r : GateClauseIndex c.gates) :
    ((F.get (finiteRowNumber c k r)).map Emitter.rawLiteral).toFinset =
      numberedClause c rank m r := by
  apply_fun fun xs : List (Finset (Nat × Bool)) => xs[(typedRowEquiv c r).val]? at h
  have hh : (typedRowEquiv c r).val < F.length := k ▸ (typedRowEquiv c r).isLt
  have hr : (typedRowList c).get (typedRowEquiv c r) = r :=
    (typedRowEquiv c).symm_apply_apply r
  simp only [List.getElem?_map, List.getElem?_eq_getElem hh,
    List.getElem?_eq_getElem (typedRowEquiv c r).isLt,Option.map_some] at h
  change some ((F.get (finiteRowNumber c k r)).map Emitter.rawLiteral).toFinset =
    some (numberedClause c rank m ((typedRowList c).get (typedRowEquiv c r))) at h
  rw [hr] at h
  exact Option.some.inj h

/-- Literal membership at each physical clause index, with its original sign.
This is the interface needed by both triangle crossing edges and wire lifetimes. -/
theorem numeric_literal_at {I : Type} [Fintype I] [DecidableEq I] (c : Checked I)
    (rank : I → Nat) (m : Nat) (hr : Function.Injective rank) (hm : ∀ x, rank x < m)
    (hc : Fintype.card I = m) (F : Emitter.WireCNF (m+c.table.length))
    (h : F.map (fun lits => (lits.map Emitter.rawLiteral).toFinset) =
      (typedRowList c).map (numberedClause c rank m))
    (k : (typedRowList c).length = F.length) (r : GateClauseIndex c.gates)
    (l : (I ⊕ Fin c.table.length) × Bool) :
    (⟨typedWireEquiv rank m _ hr hm hc l.1,l.2⟩ : WidthPaper.Literal (m+c.table.length)) ∈
      F.get (finiteRowNumber c k r) ↔ l ∈ gateCNF c.gates c.out r := by
  let nlit : WidthPaper.Literal (m+c.table.length) := ⟨typedWireEquiv rank m _ hr hm hc l.1,l.2⟩
  have he := finite_row_at c rank m F h k r
  have hf : Function.Injective (@Emitter.rawLiteral (m+c.table.length)) := by
    intro a b h
    rcases a with ⟨a,sa⟩
    rcases b with ⟨b,sb⟩
    have hab : a = b := Fin.ext (congrArg Prod.fst h)
    have hs : sa = sb := congrArg Prod.snd h
    cases hab
    cases hs
    rfl
  have he' : Emitter.rawLiteral nlit = (typedNumber rank m l.1,l.2) := rfl
  constructor
  · intro hl
    have hn : Emitter.rawLiteral nlit ∈ ((F.get (finiteRowNumber c k r)).map Emitter.rawLiteral).toFinset :=
      List.mem_toFinset.mpr (List.mem_map.mpr ⟨nlit,hl,rfl⟩)
    rw [he,he'] at hn
    obtain ⟨x,hx,heq⟩ := mem_image.mp hn
    have hs := congrArg (fun y : Nat × Bool => y.2) heq
    have hl' : x = l := Prod.ext (typedNumber_injective rank m hr hm (congrArg Prod.fst heq)) hs
    exact hl' ▸ hx
  · intro hl
    have hn : Emitter.rawLiteral nlit ∈ numberedClause c rank m r :=
      mem_image.mpr ⟨l,hl,he'.symm⟩
    rw [← he] at hn
    obtain ⟨x,hx,hxl⟩ := List.mem_map.mp (List.mem_toFinset.mp hn)
    change nlit ∈ _
    exact (hf hxl) ▸ hx

#print axioms numericWireSite
#print axioms numericRowSite
#print axioms finite_row_at
#print axioms numeric_literal_at

end WidthPaper.FinalEmitter
