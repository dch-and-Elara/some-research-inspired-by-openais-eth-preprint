import ActualOne

namespace CNFTrace

open Finset Crown CrownCompose CNFCompiler

variable {V W I : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
  [Fintype I] [DecidableEq I]

omit [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W] in
theorem mem_relabel_equiv (e : V ≃ W) (E : Finset (V × V)) (x y : W) :
    (x,y) ∈ relabelEdges e.toEmbedding E ↔ (e.symm x,e.symm y) ∈ E := by
  constructor
  · intro hh
    obtain ⟨⟨a,b⟩,ha,hr⟩ := mem_map.mp hh
    have h₁ : e a = x := congrArg Prod.fst hr
    have h₂ : e b = y := congrArg Prod.snd hr
    simpa [← h₁,← h₂] using ha
  · intro hh
    exact mem_map.mpr ⟨_,hh,by simp⟩

private theorem crown_base_mem (h : I ↪ V) (E : Finset (V × V)) (x y : V) :
    (Sum.inl x,Sum.inl y) ∈ edges h E ↔ (x,y) ∈ E := by
  simp [edges]

private theorem crown_mark_mem (h : I ↪ V) (E : Finset (V × V)) (x : V) (y : I) :
    (Sum.inl x,Sum.inr y) ∈ edges h E ↔ x ≠ h y := by
  simp [edges, and_comm]

theorem relabel_crown (e : V ≃ W) (h : I ↪ V) (E : Finset (V × V)) :
    relabelEdges (Equiv.sumCongr e (Equiv.refl I)).toEmbedding (edges h E) =
      edges (h.trans e.toEmbedding) (relabelEdges e.toEmbedding E) := by
  ext ⟨x,y⟩
  rw [mem_relabel_equiv]
  rcases x with x | x <;> rcases y with y | y
  · simp only [Equiv.sumCongr_symm,Equiv.sumCongr_apply,Sum.map_inl,crown_base_mem,
      mem_relabel_equiv]
  · simp [crown_mark_mem, ← e.symm_apply_eq]
  · simp [edges]
  · simp [edges]

section

variable {X : Type} [Fintype X] [DecidableEq X]

def firstReindex (c : Checked X) (k : Nat) :
    NormalVertex c ⊕ Fin (3*k+1) ≃ InnerOld (FirstCount c) (X ⊕ Fin (3*k+1)) :=
  Equiv.sumAssoc (Fin (FirstCount c)) X (Fin (3*k+1))

noncomputable def zeroBase (c : Checked X) (order : Helpers c ≃ Fin (FirstCount c)) (k : Nat) :
    Finset (InnerOld (FirstCount c) (X ⊕ Fin (3*k+1)) × InnerOld (FirstCount c) (X ⊕ Fin (3*k+1))) :=
  relabelEdges (firstReindex c k).toEmbedding (sumEdges (normalGraph c order) (pathEdges (3*k+1)))

theorem zeroBase_distinct (c : Checked X) (order : Helpers c ≃ Fin (FirstCount c)) (k : Nat) :
    DistinctEdges (zeroBase c order k) :=
  relabel_distinct _ _ (sumEdges_distinct _ _ (normal_distinct c order) (path_distinct _))

theorem firstZero_iff (c : Checked X) (order : Helpers c ≃ Fin (FirstCount c))
    (f : Finset X → Bit) (hf : ∃ U, f U ≠ 0)
    (hc : ∀ U : Finset X, b (Sum.elim (readBits U) (trace c.gates (readBits U)) c.out) = f U) (k : Nat) :
    BoundedDerivative (truth (edges innerHelper (zeroBase c order k))) 0 (2*FirstCount c+k) ↔
      BoundedDerivative f 0 k := by
  let h : Fin (FirstCount c) ↪ NormalVertex c := innerHelper
  let e : X ↪ NormalVertex c := Function.Embedding.inr
  have hd : Disjoint (univ.map e) (helpers h) := by
    apply disjoint_left.mpr
    intro v hv hh
    obtain ⟨i,_,rfl⟩ := mem_map.mp hv
    obtain ⟨j,_,hj⟩ := mem_map.mp hh
    cases hj
  have hcov (v : NormalVertex c) : v ∈ (univ.map e) ∨ v ∈ helpers h := by
    cases v with
    | inl i => exact Or.inr (mem_helpers h i)
    | inr x => exact Or.inl (mem_map_of_mem e (mem_univ x))
  have hp (U : Finset (NormalVertex c)) (hU : Disjoint (helpers h) U) :
      paritySum (truth (normalGraph c order)) (helpers h) U = f (pull e U) := by
    have he : pull e U = U.toRight := by ext; simp [e]
    rw [normal_projection c order U hU,hc,he]
  let r := firstReindex c k
  have hr : (oldHelper (W := Fin (3*k+1)) h).trans r.toEmbedding = innerHelper := by
    ext i
    rfl
  have hb := protected_zero_transfer h e (normalGraph c order) f hf
    (by simpa using first_odd c) (by have h3 := first_enough c; simpa using (show 2 ≤ FirstCount c by omega))
    (normal_distinct c order) hd hcov hp k
  have ht := bcd_relabel (Equiv.sumCongr r (Equiv.refl (Fin (FirstCount c))))
    (edges (oldHelper h) (sumEdges (normalGraph c order) (pathEdges (3*k+1))))
    0 (2*FirstCount c+k)
  rw [relabel_crown, hr] at ht
  exact ht.trans (by simpa only [Fintype.card_fin] using hb)

end

noncomputable abbrev ZeroFirstCount (s : WidthPaper.SAT3) (h : live s) := FirstCount (ZeroChecked s h)

abbrev ZeroBeta (s : WidthPaper.SAT3) :=
  ZeroVars (Fin s.n) (Fin (addressWidth s)) ⊕ Fin (3*s.n+1)

noncomputable def zeroFirstBudget (s : WidthPaper.SAT3) (h : live s) := 2*ZeroFirstCount s h+s.n

abbrev EmittedZeroVertex (s : WidthPaper.SAT3) (h : live s) :=
  WidthPaper.ProtectedOuterVertex (ZeroFirstCount s h) (ZeroBeta s) (zeroFirstBudget s h)

noncomputable def emittedZeroEdges (s : WidthPaper.SAT3) (h : live s)
    (order : Helpers (ZeroChecked s h) ≃ Fin (ZeroFirstCount s h)) :
    Finset (EmittedZeroVertex s h × EmittedZeroVertex s h) :=
  WidthPaper.protectedOuterEdges (zeroBase (ZeroChecked s h) order s.n) (zeroFirstBudget s h)

noncomputable def zeroBudget (s : WidthPaper.SAT3) (h : live s) :=
  2*Fintype.card (Slots (ZeroFirstCount s h)) + zeroFirstBudget s h

noncomputable def zeroVertexDecidableEq (s : WidthPaper.SAT3) (h : live s) :
    DecidableEq (EmittedZeroVertex s h) := Classical.decEq _

private theorem bcd_decEq_iff {V : Type} (d₁ d₂ : DecidableEq V)
    (f : Finset V → Bit) (v : Bit) (k : Nat) :
    @BoundedDerivative V d₁ f v k ↔ @BoundedDerivative V d₂ f v k := by
  rw [Subsingleton.elim d₁ d₂]

theorem emitted_zero_iff (s : WidthPaper.SAT3) (h : live s)
    (order : Helpers (ZeroChecked s h) ≃ Fin (ZeroFirstCount s h)) :
    @BoundedDerivative _ (zeroVertexDecidableEq s h) (truth (emittedZeroEdges s h order))
      0 (zeroBudget s h) ↔ s.yes := by
  let c := ZeroChecked s h
  let E := zeroBase c order s.n
  have h₁ := compressed_protected_zero_iff E (first_odd c)
    (by have h3 := first_enough c; omega) (zeroBase_distinct c order s.n) (zeroFirstBudget s h)
  have h₂ := firstZero_iff c order (addressZero (addressed s (live_pos s h)))
    (zero_source_nonzero _ (live_n s h)) (checkedZero_trace s (live_pos s h)) s.n
  exact (bcd_decEq_iff _ _ _ _ _).trans (h₁.trans (h₂.trans (live_source_zero s h)))

end CNFTrace
