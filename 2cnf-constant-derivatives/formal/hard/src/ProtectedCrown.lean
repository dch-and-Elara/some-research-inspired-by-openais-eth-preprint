import PathProtection

namespace CNFCompiler

open Finset Crown CrownCompose

variable {V W I : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
  [Fintype I] [DecidableEq I]

def oldHelper (h : I ↪ V) : I ↪ V ⊕ W := h.trans Function.Embedding.inl

omit [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W] [DecidableEq I] in
theorem oldHelper_disjoint (h : I ↪ V) (T : Finset (V ⊕ W)) :
    Disjoint T (helpers (oldHelper h)) ↔ Disjoint T.toLeft (helpers h) := by
  have hmap : helpers (oldHelper (W := W) h) =
      (helpers h).map (Function.Embedding.inl : V ↪ V ⊕ W) := by simp [helpers,oldHelper,map_map]
  rw [hmap,disjoint_left,disjoint_left]
  constructor
  · intro hd v hv hh
    exact hd (show Sum.inl v ∈ T from mem_toLeft.mp hv) (mem_map_of_mem _ hh)
  · intro hd x hx hh
    obtain ⟨v,hv,rfl⟩ := mem_map.mp hh
    exact hd (mem_toLeft.mpr hx) hv

omit [Fintype V] [Fintype W] [DecidableEq I] in
theorem project_tensor (h : I ↪ V) (q : ANF V) (r : ANF W) :
    project (oldHelper h) (tensor q r) = tensor (project h q) r := by
  funext T
  have hmap : helpers (oldHelper (W := W) h) =
      (helpers h).map (Function.Embedding.inl : V ↪ V ⊕ W) := by simp [helpers,oldHelper,map_map]
  have hL : (T ∪ helpers (oldHelper h)).toLeft = T.toLeft ∪ helpers h := by
    rw [hmap]
    ext v
    simp
  have hR : (T ∪ helpers (oldHelper h)).toRight = T.toRight := by
    rw [hmap]
    ext v
    simp
  by_cases hd : Disjoint T.toLeft (helpers h)
  · have hD := (oldHelper_disjoint h T).mpr hd
    simp [project,tensor,hd,hD,hL,hR]
  · have hD : ¬ Disjoint T (helpers (oldHelper h)) := fun h' => hd ((oldHelper_disjoint h T).mp h')
    simp [project,tensor,hd,hD]

/-- The no-dummy zero-decision transfer works on an actual crown of an arbitrary
positive compiled graph with an explicitly generated protective path. -/
theorem protected_crown_zero (h : I ↪ V) (E : Finset (V × V))
    (hodd : Odd (Fintype.card I)) (hi : 2 ≤ Fintype.card I) (hE : DistinctEdges E) (k : ℕ) :
    BoundedDerivative (truth (edges (oldHelper h) (sumEdges E (pathEdges (3*k+1)))))
      0 (2 * Fintype.card I + k) ↔
      ∃ A, Disjoint A (helpers h) ∧ NoCover (project h (anfOf (truth E))) A ∧ A.card ≤ k := by
  rw [noDummy_zero_decision (oldHelper h) _
    hodd hi (sumEdges_distinct _ _ hE (path_distinct _))
    (sumEdges_vanishing h E _ (actual_path_full k)), sumEdges_anf, project_tensor]
  constructor
  · rintro ⟨T,hd,ht,hk⟩
    have hc := card_toLeft_add_card_toRight (u := T)
    rcases (noCover_tensor _ _ _).mp ht with ha | hj
    · exact ⟨T.toLeft, (oldHelper_disjoint h T).mp hd,ha,by omega⟩
    · have := actual_path_budget k T.toRight hj
      omega
  · rintro ⟨A,hd,ha,hk⟩
    refine ⟨A.disjSum ∅, (oldHelper_disjoint h _).mpr ?_,
      (noCover_tensor _ _ _).mpr (Or.inl ?_), by rw [card_disjSum]; simpa⟩
    · exact toLeft_disjSum ▸ hd
    · exact toLeft_disjSum ▸ ha

end CNFCompiler
