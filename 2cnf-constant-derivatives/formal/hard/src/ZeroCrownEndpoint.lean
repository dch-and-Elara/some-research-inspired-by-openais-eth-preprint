import ProtectedCrown
import BareProjection
import ProjectionTransfer

namespace CNFCompiler

open Finset Crown CrownCompose

variable {X V I : Type*} [Fintype X] [DecidableEq X] [Fintype V] [DecidableEq V]
  [Fintype I] [DecidableEq I]

theorem protected_zero_transfer (h : I ↪ V) (e : X ↪ V) (E : Finset (V × V))
    (f : Finset X → Bit) (hnz : ∃ U, f U ≠ 0)
    (hodd : Odd (Fintype.card I)) (hi : 2 ≤ Fintype.card I) (hE : DistinctEdges E)
    (hd : Disjoint (univ.map e) (helpers h))
    (hcov : ∀ y, y ∈ (univ : Finset X).map e ∨ y ∈ helpers h)
    (hc : ∀ U, Disjoint (helpers h) U → paritySum (truth E) (helpers h) U = f (pull e U))
    (k : ℕ) :
    BoundedDerivative (truth (edges (oldHelper h) (sumEdges E (pathEdges (3*k+1)))))
       0 (2 * Fintype.card I + k) ↔ BoundedDerivative f 0 k := by
  rw [protected_crown_zero h E hodd hi hE, project_zero_contract h e (truth E) f hd hcov hc]
  unfold BoundedDerivative
  constructor
  · rintro ⟨A,ha,hk⟩
    have hzero := (constant_zero_iff_noCover (anfOf f) A).mpr ha
    rw [eval_anfOf] at hzero
    exact ⟨A,zero_nonempty_of_nonzero f hnz A ha,hzero,hk⟩
  · rintro ⟨A,_,ha,hk⟩
    refine ⟨A,(constant_zero_iff_noCover (anfOf f) A).mp ?_,hk⟩
    rwa [eval_anfOf]

variable {m : ℕ} {β : Type*} [Fintype β] [DecidableEq β]

local instance bareVertexDecidableEq : DecidableEq (Vert m β) :=
  inferInstanceAs (DecidableEq ((Fin m ⊕ (Fin m ⊕ β)) ⊕ (Option (Fin (Nat.clog 2 m) × Bool) × Fin 3)))

omit [Fintype β] [DecidableEq β] in
private theorem bareBoundary_left (v : CrownGadget.CrownVertex m β) :
    bareBoundary ((Equiv.sumComm (InnerOld m β) (Fin m)).symm v) =
      (Sum.inl v : Vert m β) := by simp [bareBoundary]

private theorem dense_crown_nonzero (E : Finset (InnerOld m β × InnerOld m β))
    (hodd : Odd m) (hi : 2 ≤ m) (hE : DistinctEdges E) :
    ∃ U, truth (edges innerHelper E) U ≠ 0 := by
  classical
  by_contra! hn
  let q := anfOf (truth E)
  have hreal : eval (coeff innerHelper q) = truth (edges innerHelper E) :=
    funext (realizes_positive_crown innerHelper q E (by simpa using hodd) hE
      (congrFun (eval_anfOf _)))
  have hz : eval (coeff innerHelper q) = eval (fun _ => 0) := by
    rw [hreal]
    funext U
    simp [eval,hn U]
  have hcoeff := anf_eq_of_eval_eq hz
  let i : Fin m := ⟨0, by omega⟩
  exact one_ne_zero ((markerGuard_supported innerHelper q (by simpa using hi) i).symm.trans
    (congrFun hcoeff (markerGuard (InnerOld m β) i)))

/-- The actual compressed second crown, with its path and no dummy,
decides exactly the budgeted zero decision on the dense first crown. -/
theorem compressed_protected_zero_iff (E : Finset (InnerOld m β × InnerOld m β))
    (hodd : Odd m) (hi : 2 ≤ m) (hE : DistinctEdges E) (k : ℕ) :
    BoundedDerivative (truth (edges (oldHelper (bareHelper : Slots m ↪ Vert m β))
      (sumEdges (compressedBare E) (pathEdges (3*k+1))))) 0 (2 * Fintype.card (Slots m) + k) ↔
    BoundedDerivative (truth (edges innerHelper E)) 0 k := by
  classical
  refine protected_zero_transfer bareHelper bareBoundary (compressedBare E)
    (truth (edges innerHelper E)) (dense_crown_nonzero E hodd hi hE) ?_ ?_
    (compressedBare_distinct E hE) ?_ ?_ (compressedBare_projection E) k
  · have h := (outerStage E hE).odd
    exact h
  · have h := (outerStage E hE).enough
    omega
  · apply disjoint_left.mpr
    intro v hv hh
    obtain ⟨a,_,rfl⟩ := mem_map.mp hv
    obtain ⟨b,_,hb⟩ := mem_map.mp hh
    cases a <;> simp [bareBoundary,bareHelper] at hb
  · intro v
    cases v with
    | inl b =>
      exact Or.inl (mem_map.mpr ⟨_,mem_univ _,bareBoundary_left b⟩)
    | inr p =>
      exact Or.inr (mem_map_of_mem _ (mem_univ p))

end CNFCompiler
