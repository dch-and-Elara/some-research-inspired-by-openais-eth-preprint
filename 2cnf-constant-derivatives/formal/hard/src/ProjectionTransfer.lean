import Compose

namespace CNFCompiler

open Finset Crown CrownCompose
open scoped BigOperators

variable {X Y I : Type*} [Fintype X] [Fintype I] [DecidableEq X] [DecidableEq Y]

theorem projection_coeff (h : I ↪ Y) (e : X ↪ Y) (g : Finset Y → Bit) (f : Finset X → Bit)
    (hd : Disjoint (univ.map e) (helpers h))
    (hc : ∀ U, Disjoint (helpers h) U → paritySum g (helpers h) U = f (pull e U)) :
    project h (anfOf g) = push e (anfOf f) := by
  apply anf_eq_of_eval_eq
  funext U
  have hsd : Disjoint (helpers h) (U \ helpers h) := disjoint_sdiff
  have hdrop : eval (project h (anfOf g)) U = eval (project h (anfOf g)) (U \ helpers h) := by
    symm
    unfold eval
    apply sum_subset (powerset_mono.mpr sdiff_subset)
    intro A hA hx
    apply if_neg
    intro ha
    apply hx
    exact mem_powerset.mpr fun x h => mem_sdiff.mpr
      ⟨mem_powerset.mp hA h, disjoint_left.mp ha h⟩
  have hp : pull e (U \ helpers h) = pull e U := by
    ext x
    have hnot : e x ∉ helpers h := disjoint_left.mp hd (mem_map_of_mem _ (mem_univ x))
    simp [hnot]
  rw [hdrop, ← project_realizes_helper_derivative h (anfOf g) hsd, eval_anfOf, hc _ hsd,
    eval_push, eval_anfOf, hp]

omit [DecidableEq X] in
theorem noCover_push_map (e : X ↪ Y) (q : ANF X) (A : Finset X) :
    NoCover (push e q) (A.map e) ↔ NoCover q A := by
  constructor
  · intro h B hB
    have h' := h (B.map e) (map_subset_map.mpr hB)
    simpa [push,map_subset_map.mpr (subset_univ B)] using h'
  · intro h B hB
    by_cases h' : B ⊆ (univ : Finset X).map e
    · have ha : A ⊆ pull e B := fun x hx => (mem_pull _ _ _).mpr (hB (mem_map_of_mem _ hx))
      simp [push,h',h _ ha]
    · simp [push,h']

/-- Transfers the zero budget when the public embedding covers the helper complement. -/
theorem project_zero_contract (h : I ↪ Y) (e : X ↪ Y) (g : Finset Y → Bit) (f : Finset X → Bit)
    (hd : Disjoint (univ.map e) (helpers h))
    (hcov : ∀ y, y ∈ (univ : Finset X).map e ∨ y ∈ helpers h)
    (hc : ∀ U, Disjoint (helpers h) U → paritySum g (helpers h) U = f (pull e U)) (k : ℕ) :
    (∃ A, Disjoint A (helpers h) ∧ NoCover (project h (anfOf g)) A ∧ A.card ≤ k) ↔
      ∃ A, NoCover (anfOf f) A ∧ A.card ≤ k := by
  rw [projection_coeff h e g f hd hc]
  constructor
  · rintro ⟨A,ha,hq,hk⟩
    have hsub : A ⊆ (univ : Finset X).map e := fun y hy =>
      (hcov y).resolve_right (disjoint_left.mp ha hy)
    have hm : (pull e A).map e = A := by
      ext y
      constructor
      · intro hy
        obtain ⟨x,hx,rfl⟩ := mem_map.mp hy
        exact (mem_pull _ _ _).mp hx
      · intro hy
        obtain ⟨x,_,rfl⟩ := mem_map.mp (hsub hy)
        exact mem_map_of_mem _ ((mem_pull _ _ _).mpr hy)
    have hsize : (pull e A).card = A.card := by simpa only [card_map] using congrArg Finset.card hm
    rw [← hm] at hq
    exact ⟨pull e A,(noCover_push_map e _ _).mp hq,by rwa [hsize]⟩
  · rintro ⟨A,ha,hk⟩
    have hsd : Disjoint (A.map e) (helpers h) :=
      hd.mono_left (map_subset_map.mpr (subset_univ _))
    exact ⟨A.map e,hsd,(noCover_push_map e _ _).mpr ha,by rwa [card_map]⟩

omit [Fintype X] [Fintype I] [DecidableEq X] in
theorem zero_nonempty_of_nonzero (g : Finset Y → Bit) (hg : ∃ U, g U ≠ 0)
    (A : Finset Y) (ha : NoCover (anfOf g) A) : A.Nonempty := by
  by_contra! h
  have hA := not_nonempty_iff_eq_empty.mp h
  obtain ⟨U,hU⟩ := hg
  have hz := (constant_zero_iff_noCover _ _).mpr ha U (by simp [hA])
  rw [eval_anfOf,hA] at hz
  exact hU (by simpa [paritySum] using hz)

end CNFCompiler
