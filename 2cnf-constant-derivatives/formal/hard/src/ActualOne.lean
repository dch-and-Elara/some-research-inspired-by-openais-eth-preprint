import PaddedGraph
import OuterZero

namespace CNFTrace

open Finset Crown CrownCompose CNFCompiler
open scoped BigOperators

def live (s : WidthPaper.SAT3) : Prop := [] ∉ normalized s ∧ 2 ≤ (normalized s).length

theorem live_pos (s : WidthPaper.SAT3) (h : live s) : 0 < (normalized s).length := by
  have := h.2
  omega

theorem live_clause (s : WidthPaper.SAT3) (h : live s) :
    ∃ y, (addressed s (live_pos s h) y).Nonempty := by
  let j : Fin (normalized s).length := ⟨0,live_pos s h⟩
  have hn : (normalized s).get j ≠ [] :=
    fun he => h.1 (he ▸ List.get_mem _ j)
  obtain ⟨l,ls,he⟩ := List.exists_cons_of_ne_nil hn
  obtain ⟨row,hr⟩ := rowIndex_surjective s (live_pos s h) j
  refine ⟨addressEquiv _ row,(l.index,l.sign),?_⟩
  have hl : l ∈ (normalized s).get j := by rw [he]; simp
  simpa [addressed,rowClause,hr] using
    (show ∃ a ∈ (normalized s).get j, a.index = l.index ∧ a.sign = l.sign from ⟨l,hl,rfl,rfl⟩)

theorem live_n (s : WidthPaper.SAT3) (h : live s) : 0 < s.n := by
  obtain ⟨_,⟨i,v⟩,_⟩ := live_clause s h
  have := i.isLt
  omega

theorem live_source_one (s : WidthPaper.SAT3) (h : live s) :
    BoundedDerivative (ClauseAddress.gadget (addressed s (live_pos s h))) 1 s.n ↔ s.yes := by
  rw [bounded_bcd_iff_maximal, ← addressed_sat s (live_pos s h)]
  have hg := ClauseAddress.exists_small_maximal_iff (addressed s (live_pos s h))
    (by simpa using live_n s h)
  rw [← hg]
  simp only [Fintype.card_fin]
  constructor
  · rintro ⟨A,ha,hm,hk⟩
    exact ⟨A,ha,hk,hm⟩
  · rintro ⟨A,ha,hk,hm⟩
    exact ⟨A,ha,hm,hk⟩

theorem live_source_zero (s : WidthPaper.SAT3) (h : live s) :
    BoundedDerivative (addressZero (addressed s (live_pos s h))) 0 s.n ↔ s.yes := by
  simpa only [Fintype.card_fin] using
    (addressZero_iff (addressed s (live_pos s h)) (by simpa using live_n s h)).trans
      (addressed_sat s (live_pos s h))

theorem zero_source_nonzero {n k : Nat}
    (C : ClauseAddress.AddressedClauses (Fin n) (Fin k)) (hn : 0 < n) :
    ∃ U, addressZero C U ≠ 0 := by
  classical
  let i : Fin n := ⟨0,hn⟩
  refine ⟨zeroGuard i,?_⟩
  rw [addressZero_formula]
  have hi (v : Bool) : (i,v) ∉ (zeroGuard (Y := Fin k) i).toLeft.toLeft := by
    cases v <;> simp [zeroGuard,selectorPair]
  rw [prod_eq_zero (mem_univ i) (by simp [hi]),zero_add,sum_eq_single_of_mem i (mem_univ i)]
  · simp [bit,one_ne_zero]
  · intro j _ hj
    have his : (Sum.inl (Sum.inl (i,true)) : ZeroVars (Fin n) (Fin k)) ∈ zeroGuard j := by
      simp [zeroGuard,selectorPair,Ne.symm hj]
    have hin : (Sum.inl (Sum.inl (i,true)) : ZeroVars (Fin n) (Fin k)) ∉ zeroGuard i := by
      simp [zeroGuard,selectorPair]
    have hn' : ¬ (zeroGuard (Y := Fin k) j ⊆ zeroGuard i) := fun h => hin (h his)
    exact if_neg hn'

noncomputable abbrev OneChecked (s : WidthPaper.SAT3) (h : live s) := checkedOne s (live_pos s h)
noncomputable abbrev ZeroChecked (s : WidthPaper.SAT3) (h : live s) := checkedZero s (live_pos s h)

section One

variable {I : Type} [Fintype I] [DecidableEq I]

def addDummy (c : Checked I) : NormalVertex c ↪ InnerOld (FirstCount c) (I ⊕ Fin 1) :=
  (Function.Embedding.refl _).sumMap Function.Embedding.inl

def withDummyPublic (c : Checked I) : I ↪ InnerOld (FirstCount c) (I ⊕ Fin 1) :=
  (Function.Embedding.inr : I ↪ NormalVertex c).trans (addDummy c)

noncomputable def oneBase (c : Checked I) (order : Helpers c ≃ Fin (FirstCount c)) :
    Finset (InnerOld (FirstCount c) (I ⊕ Fin 1) × InnerOld (FirstCount c) (I ⊕ Fin 1)) :=
  relabelEdges (addDummy c) (normalGraph c order)

theorem oneBase_distinct (c : Checked I) (order : Helpers c ≃ Fin (FirstCount c)) :
    DistinctEdges (oneBase c order) := relabel_distinct _ _ (normal_distinct c order)

private theorem dummy_not_map (c : Checked I) (A : Finset (NormalVertex c)) :
    Sum.inr (.inr 0) ∉ A.map (addDummy c) := by
  intro h
  obtain ⟨r,_,hr⟩ := mem_map.mp h
  cases r <;> cases hr

private theorem oneBase_fresh (c : Checked I) (order : Helpers c ≃ Fin (FirstCount c)) :
    Fresh (innerHelper : Fin (FirstCount c) ↪ _) (anfOf (truth (oneBase c order))) (.inr (.inr 0)) := by
  refine ⟨by simp [helpers,innerHelper],?_⟩
  have hh : anfOf (truth (oneBase c order)) = push (addDummy c) (anfOf (truth (normalGraph c order))) := by
    apply anf_eq_of_eval_eq
    funext U
    rw [eval_anfOf,eval_push,eval_anfOf,oneBase,relabel_truth]
  intro A ha
  rw [hh]
  exact if_neg (fun h => dummy_not_map c univ (h ha))

noncomputable def firstOne (c : Checked I) (order : Helpers c ≃ Fin (FirstCount c)) :
    Stage (InnerOld (FirstCount c) (I ⊕ Fin 1)) (Fin (FirstCount c)) where
  helper := innerHelper
  base := oneBase c order
  baseANF := anfOf (truth (oneBase c order))
  dummy := .inr (.inr 0)
  enough := by simpa using first_enough c
  odd := by simpa using first_odd c
  fresh := oneBase_fresh c order
  distinct := oneBase_distinct c order
  realizes := congrFun (eval_anfOf _)

theorem firstOne_projects (c : Checked I) (order : Helpers c ≃ Fin (FirstCount c))
    (f : Finset I → Bit)
    (hc : ∀ U : Finset I, b (Sum.elim (readBits U) (trace c.gates (readBits U)) c.out) = f U) :
    (firstOne c order).Projects (withDummyPublic c) f := by
  have hm : (helpers (innerHelper : Fin (FirstCount c) ↪ NormalVertex c)).map (addDummy c) =
      helpers (innerHelper : Fin (FirstCount c) ↪ InnerOld (FirstCount c) (I ⊕ Fin 1)) := by
    rw [helpers,helpers,map_map]
    rfl
  constructor
  · apply disjoint_left.mpr
    intro v hv hh
    obtain ⟨i,_,rfl⟩ := mem_map.mp hv
    obtain ⟨j,_,hj⟩ := mem_map.mp hh
    cases hj
  · intro U hu
    change Disjoint (helpers (innerHelper : Fin (FirstCount c) ↪ InnerOld (FirstCount c) (I ⊕ Fin 1))) U at hu
    have hd : Disjoint (helpers (innerHelper : Fin (FirstCount c) ↪ NormalVertex c))
        (pull (addDummy c) U) := by
      apply disjoint_left.mpr
      intro v hv hp
      exact disjoint_left.mp hu (hm ▸ mem_map_of_mem _ hv) ((mem_pull _ _ _).mp hp)
    have he : (pull (addDummy c) U).toRight = pull (withDummyPublic c) U := by
      ext i
      simp [withDummyPublic]
    change paritySum (truth (oneBase c order)) (helpers innerHelper) U = _
    rw [← hm,oneBase,relabel_parity,normal_projection c order _ hd,he,hc]

end One

noncomputable def emittedOneStage (s : WidthPaper.SAT3) (h : live s)
    (order : Helpers (OneChecked s h) ≃ Fin (FirstCount (OneChecked s h))) :=
  outerStage (firstOne (OneChecked s h) order).base (firstOne (OneChecked s h) order).distinct

theorem emitted_one_iff (s : WidthPaper.SAT3) (h : live s)
    (order : Helpers (OneChecked s h) ≃ Fin (FirstCount (OneChecked s h))) :
    BoundedDerivative (emittedOneStage s h order).output 1
      ((emittedOneStage s h order).cost + ((firstOne (OneChecked s h) order).cost + s.n)) ↔ s.yes := by
  let c := OneChecked s h
  let first := firstOne c order
  have hk : first.cost + s.n < first.guardSize := by
    have hn := live_n s h
    change 2 * Fintype.card (Fin (FirstCount c)) + s.n <
      Fintype.card ((Fin (FirstCount c) ⊕ (AddrVars (Fin s.n) (Fin (addressWidth s)) ⊕ Fin 1)) ⊕
        Fin (FirstCount c)) - 1
    simp only [Fintype.card_sum,Fintype.card_fin,Fintype.card_prod,Fintype.card_bool]
    omega
  have hp := firstOne_projects c order (ClauseAddress.gadget (addressed s (live_pos s h)))
    (checkedOne_trace s (live_pos s h))
  have hn := addressed_nonconstant (addressed s (live_pos s h))
    (by simpa using live_n s h) (live_clause s h)
  exact (actual_two_crowns_bcd_iff first rfl _ _ hp hn _ hk).trans (live_source_one s h)

end CNFTrace
