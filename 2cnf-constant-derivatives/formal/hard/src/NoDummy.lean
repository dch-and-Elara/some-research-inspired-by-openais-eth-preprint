import ActualGadget

namespace CNFCompiler

open Finset Crown CrownCompose
open scoped BigOperators

variable {Y I : Type*} [Fintype Y] [Fintype I] [DecidableEq Y] [DecidableEq I]

/-- Exact condition for the no-dummy guard argument. The second field is the
parity when a single helper is pinned to zero, with every other bit summed. -/
structure Vanishing (h : I ↪ Y) (q : ANF Y) : Prop where
  full : q univ = 0
  helper : ∀ i, q (univ.erase (h i)) = 0

theorem noDummy_helper_guard (h : I ↪ Y) (q : ANF Y)
    (hv : Vanishing h q) (hi : 0 < Fintype.card I) (i : I) :
    coeff h q (helperGuard h i) = 1 := by
  classical
  simp only [helperGuard, lift, coeff, toLeft_disjSum, toRight_disjSum]
  rw [splitCoeff_full_markers h q _ hi, hv.helper i, zero_add]
  rw [sum_eq_single_of_mem i (mem_univ i)]
  · simp [delta]
  · intro j _ hj
    apply if_neg
    intro he
    have hn : h i ≠ h j := fun he' => hj (h.injective he').symm
    have hm : h i ∈ (univ : Finset Y).erase (h j) := mem_erase.mpr ⟨hn,mem_univ _⟩
    rw [← he] at hm
    exact (mem_erase.mp hm).1 rfl

private theorem core_subset_from_guards (h : I ↪ Y) (q : ANF Y)
    (hv : Vanishing h q) (hi : 2 ≤ Fintype.card I)
    {S : Finset (Y ⊕ I)} (hs : NoCover (coeff h q) S) : core h ⊆ S := by
  have hp : 0 < Fintype.card I := by omega
  intro a ha
  cases a with
  | inl y =>
    have hy : y ∈ helpers h := by simpa [core] using ha
    obtain ⟨i,_,rfl⟩ := mem_map.mp hy
    by_contra hn
    have hsub : S ⊆ helperGuard h i := by
      rw [helperGuard_eq_erase]
      exact subset_erase.mpr ⟨subset_univ _,hn⟩
    exact one_ne_zero ((noDummy_helper_guard h q hv hp i).symm.trans (hs _ hsub))
  | inr i =>
    by_contra hn
    have hsub : S ⊆ markerGuard Y i := by
      rw [markerGuard_eq_erase]
      exact subset_erase.mpr ⟨subset_univ _,hn⟩
    exact one_ne_zero ((markerGuard_supported h q hi i).symm.trans (hs _ hsub))

theorem noCover_noDummy_iff (h : I ↪ Y) (q : ANF Y)
    (hv : Vanishing h q) (hi : 2 ≤ Fintype.card I) (S : Finset (Y ⊕ I)) :
    NoCover (coeff h q) S ↔ core h ⊆ S ∧ NoCover q S.toLeft := by
  have hp : 0 < Fintype.card I := by omega
  constructor
  · intro hz
    have hc := core_subset_from_guards h q hv hi hz
    refine ⟨hc, fun B hB => ?_⟩
    have hsub : S ⊆ lift B := subset_disjSum.mpr ⟨hB, subset_univ _⟩
    have hh := hz (lift B) hsub
    rw [coeff_of_core_subset hp (hc.trans hsub)] at hh
    simpa [lift] using hh
  · rintro ⟨hc,hz⟩ B hB
    rw [coeff_of_core_subset hp (hc.trans hB)]
    exact hz _ (toLeft_subset_toLeft hB)

theorem noDummy_zero_decision (h : I ↪ Y) (E : Finset (Y × Y))
    (hodd : Odd (Fintype.card I)) (hi : 2 ≤ Fintype.card I) (he : DistinctEdges E)
    (hv : Vanishing h (anfOf (truth E))) (k : ℕ) :
    BoundedDerivative (truth (edges h E)) 0 (2 * Fintype.card I + k) ↔
      ∃ A, Disjoint A (helpers h) ∧ NoCover (project h (anfOf (truth E))) A ∧ A.card ≤ k := by
  let q := anfOf (truth E)
  have htruth : eval (coeff h q) = truth (edges h E) :=
    funext (realizes_positive_crown h q E hodd he (congrFun (eval_anfOf _)))
  rw [← htruth, BoundedDerivative]
  simp_rw [constant_zero_iff_noCover, noCover_noDummy_iff h q hv hi]
  have hsize : (helpers h).card = Fintype.card I := by simp [helpers]
  constructor
  · rintro ⟨S,_,⟨hc,hq⟩,hk⟩
    obtain ⟨hl,hr⟩ := disjSum_subset.mp hc
    let A := S.toLeft \ helpers h
    have ha : Disjoint A (helpers h) := sdiff_disjoint
    have hau : A ∪ helpers h = S.toLeft := sdiff_union_of_subset hl
    have hproj : NoCover (project h q) A :=
      (projected_noCover_iff h q ha).mpr (hau ▸ hq)
    have hr' : S.toRight = univ := Subset.antisymm (subset_univ _) hr
    have hcard : S.card = A.card + 2 * Fintype.card I := by
      rw [← card_toLeft_add_card_toRight, hr', ← hau, card_union_of_disjoint ha, hsize, card_univ]
      omega
    exact ⟨A,ha,hproj,by omega⟩
  · rintro ⟨A,ha,hproj,hk⟩
    let S : Finset (Y ⊕ I) := lift (A ∪ helpers h)
    have hc : core h ⊆ S := by
      apply disjSum_subset.mpr
      simp [S,lift,subset_union_right]
    have hh : NoCover q S.toLeft := by
      simpa only [S,lift,toLeft_disjSum] using (projected_noCover_iff h q ha).mp hproj
    have hsize' : S.card = A.card + 2 * Fintype.card I := by
      change (lift (I := I) (A ∪ helpers h)).card = _
      rw [lift,card_disjSum,card_union_of_disjoint ha,hsize,card_univ]
      omega
    exact ⟨S,Finset.card_pos.mp (show 0 < S.card by
      have hip : 0 < Fintype.card I := by omega
      omega),⟨hc,hh⟩,by omega⟩

/-- The actual second crown without the unused dummy in ActualGadget.
The old compressed graph is restricted to its real vertex summand. -/
noncomputable def compressedBare {m : ℕ} {β : Type*} [Fintype β] [DecidableEq β]
    (E : Finset (CrownCompose.InnerOld m β × CrownCompose.InnerOld m β)) :
    Finset (CrownCompose.Vert m β × CrownCompose.Vert m β) := by
  classical
  exact univ.filter fun p => (Sum.inl p.1, Sum.inl p.2) ∈ CrownCompose.compressedEdges E

end CNFCompiler
