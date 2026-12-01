import NumericSites
import WidthLive

open CNFTrace CNFCompiler Finset

namespace WidthPaper.FinalEmitter

private theorem canonical_use_spec {I C : Type} [Fintype C] [DecidableEq I]
    (cl : C → CNFCompiler.Clause I) (r : C ≃ Fin (Fintype.card C)) (w : I ≃ Fin n) (v : I)
    (j : Fin (Fintype.card C+n)) :
    j ∈ gateUses cl r w v ↔
      (∃ c, (r c).val = j.val ∧ ∃ s, (v,s) ∈ cl c) ∨
      ((¬ ∃ c s, (v,s) ∈ cl c) ∧ j.val = Fintype.card C+(w v).val) := by
  have hit (u : Fin (Fintype.card C+n)) :
      u ∈ (univ.filter fun t => if h : t.val < Fintype.card C then
        decide (v ∈ (cl (r.symm ⟨t.val,h⟩)).image Prod.fst) else false) ↔
      ∃ c, (r c).val = u.val ∧ ∃ s, (v,s) ∈ cl c := by
    simp only [mem_filter,mem_univ,true_and]
    by_cases h : u.val < Fintype.card C
    · rw [dif_pos h,decide_eq_true_eq]
      constructor
      · intro H
        obtain ⟨⟨a,s⟩,ha,rfl⟩ := mem_image.mp H
        exact ⟨r.symm ⟨u.val,h⟩,by simp,⟨s,ha⟩⟩
      · rintro ⟨c,hc,s,hs⟩
        have he : r.symm ⟨u.val,h⟩ = c := by apply r.injective; exact (r.apply_symm_apply _).trans (Fin.ext hc.symm)
        exact mem_image.mpr ⟨(v,s),he.symm ▸ hs,rfl⟩
    · rw [dif_neg h]
      constructor
      · intro hf; contradiction
      · rintro ⟨c,hc,_⟩
        exact False.elim (h (hc ▸ (r c).isLt))
  have H : (univ.filter fun t : Fin (Fintype.card C+n) =>
      if ht : t.val < Fintype.card C then
        decide (v ∈ (cl (r.symm ⟨t.val,ht⟩)).image Prod.fst) else false).Nonempty ↔
      ∃ c s, (v,s) ∈ cl c := by
    constructor
    · rintro ⟨u,hu⟩
      obtain ⟨c,_,s,hs⟩ := (hit u).mp hu
      exact ⟨c,s,hs⟩
    · rintro ⟨c,s,hs⟩
      exact ⟨clauseHost r c,(hit _).mpr ⟨c,rfl,s,hs⟩⟩
  unfold gateUses
  dsimp only
  split
  · rename_i hh
    rw [hit]
    exact ⟨Or.inl,fun he => he.resolve_right (fun h' => h'.1 (H.mp hh))⟩
  · rename_i hh
    have hx := mt H.mpr hh
    rw [mem_singleton]
    constructor
    · intro hd
      exact Or.inr ⟨hx,congrArg Fin.val hd⟩
    · rintro (⟨c,_,s,hs⟩ | ⟨_,he⟩)
      · exact (hx ⟨c,s,hs⟩).elim
      · exact Fin.ext he

open private WidthPaper.Emitter.hits WidthPaper.Emitter.clauseTime WidthPaper.Emitter.fallback
  from TriangleLayout in
private theorem actual_use_spec (F : Emitter.WireCNF w) (v : Fin w) (j : Fin (F.length+w)) :
    j ∈ Emitter.actualUses F v ↔
      (∃ c : Fin F.length, c.val = j.val ∧ ∃ s, (⟨v,s⟩ : WidthPaper.Literal w) ∈ F.get c) ∨
      ((¬ ∃ (c : Fin F.length) (s : Bool), (⟨v,s⟩ : WidthPaper.Literal w) ∈ F.get c) ∧
        j.val = F.length+v.val) := by
  have hit (u : Fin (F.length+w)) : u ∈ WidthPaper.Emitter.hits F v ↔
      ∃ c : Fin F.length, c.val = u.val ∧ ∃ s, (⟨v,s⟩ : WidthPaper.Literal w) ∈ F.get c := by
    unfold WidthPaper.Emitter.hits
    constructor
    · intro hu
      obtain ⟨c,hc,hval⟩ := mem_map.mp hu
      obtain ⟨l,hl,hv⟩ := List.any_eq_true.mp (mem_filter.mp hc).2
      have he : l.index = v := beq_iff_eq.mp hv
      refine ⟨c,congrArg Fin.val hval,l.sign,?_⟩
      cases l
      cases he
      exact hl
    · rintro ⟨c,hc,s,hs⟩
      refine mem_map.mpr ⟨c,mem_filter.mpr ⟨mem_univ _,?_⟩,Fin.ext hc⟩
      exact List.any_eq_true.mpr ⟨⟨v,s⟩,hs,beq_self_eq_true _⟩
  have H : (WidthPaper.Emitter.hits F v).Nonempty ↔
      ∃ (c : Fin F.length) (s : Bool), (⟨v,s⟩ : WidthPaper.Literal w) ∈ F.get c := by
    constructor
    · rintro ⟨u,hu⟩
      obtain ⟨c,_,s,hs⟩ := (hit u).mp hu
      exact ⟨c,s,hs⟩
    · rintro ⟨c,s,hs⟩
      exact ⟨WidthPaper.Emitter.clauseTime c,(hit _).mpr ⟨c,rfl,s,hs⟩⟩
  unfold Emitter.actualUses
  split
  · rename_i hh
    rw [hit]
    exact ⟨Or.inl,fun he => he.resolve_right (fun h' => h'.1 (H.mp hh))⟩
  · rename_i hh
    have hx := mt H.mpr hh
    rw [mem_singleton]
    constructor
    · intro hd
      exact Or.inr ⟨hx,congrArg Fin.val hd⟩
    · rintro (⟨c,_,s,hs⟩ | ⟨_,he⟩)
      · exact (hx ⟨c,s,hs⟩).elim
      · exact Fin.ext he

/-- Exact correspondence of intervals, including a wire absent in every
clause. The row length and fallback banks may use different Fin types
with the same numerical coordinates. -/
theorem numeric_interval_bridge {I C : Type} [Fintype I] [Fintype C] [DecidableEq I]
    (cl : C → CNFCompiler.Clause I) (r : C ≃ Fin (Fintype.card C)) (w : I ≃ Fin n)
    (F : Emitter.WireCNF n') (we : I ≃ Fin n') (re : C ≃ Fin F.length)
    (hew : ∀ v, (we v).val = (w v).val)
    (he : ∀ c, (re c).val = (r c).val)
    (hcl : ∀ v s c, (⟨we v,s⟩ : WidthPaper.Literal n') ∈ F.get (re c) ↔ (v,s) ∈ cl c)
    (v : I) (j : Fin (Fintype.card C+n)) :
    let ht : Fintype.card C+n = F.length+n' := by
      have hk := Fintype.card_congr re
      rw [Fintype.card_fin] at hk
      have hw := (Fintype.card_congr w).symm.trans (Fintype.card_congr we)
      simpa only [Fintype.card_fin] using congrArg₂ (· + ·) hk hw
    (Emitter.wireSpan F (we v)).Contains (Fin.cast ht j) ↔ v ∈ gateLive cl r w j := by
  let ht : Fintype.card C+n = F.length+n' := by
    have hk := Fintype.card_congr re
    rw [Fintype.card_fin] at hk
    have hw := (Fintype.card_congr w).symm.trans (Fintype.card_congr we)
    simpa only [Fintype.card_fin] using congrArg₂ (· + ·) hk hw
  have hk : Fintype.card C = F.length := by
    simpa only [Fintype.card_fin] using Fintype.card_congr re
  have hits (u : Fin (Fintype.card C+n)) :
      Fin.cast ht u ∈ Emitter.actualUses F (we v) ↔ u ∈ gateUses cl r w v := by
    rw [actual_use_spec,canonical_use_spec]
    simp only [Fin.coe_cast,hew]
    have hm (x : Fin F.length) (s : Bool) : (⟨we v,s⟩ : WidthPaper.Literal n') ∈ F.get x ↔
        (v,s) ∈ cl (re.symm x) := by
      simpa only [Equiv.apply_symm_apply] using hcl v s (re.symm x)
    constructor
    · rintro (⟨c,hc,s,hs⟩ | ⟨hf,hval⟩)
      · exact Or.inl ⟨re.symm c,by simpa [← he] using hc,s,(hm c s).mp hs⟩
      · refine Or.inr ⟨?_,by simpa only [hk] using hval⟩
        rintro ⟨c,s,hs⟩
        exact hf ⟨re c,s,(hcl v s c).mpr hs⟩
    · rintro (⟨c,hc,s,hs⟩ | ⟨hf,hval⟩)
      · exact Or.inl ⟨re c,(he c).trans hc,s,(hcl v s c).mpr hs⟩
      · refine Or.inr ⟨?_,by simpa only [hk] using hval⟩
        rintro ⟨c,s,hs⟩
        exact hf ⟨re.symm c,s,(hm c s).mp hs⟩
  rw [cutoff_live]
  change (Emitter.wireSpan F (we v)).Contains (Fin.cast ht j) ↔ _
  constructor
  · intro hj
    let lo := (Emitter.wireSpan F (we v)).first
    let hi := (Emitter.wireSpan F (we v)).last
    refine ⟨Fin.cast ht.symm lo,Fin.cast ht.symm hi,(hits _).mp ?_,(hits _).mp ?_,hj.1,hj.2⟩
    · simpa only [Fin.cast_cast,Fin.cast_eq_self] using min'_mem (Emitter.actualUses F (we v))
        (Emitter.actualUses_nonempty F (we v))
    · simpa only [Fin.cast_cast,Fin.cast_eq_self] using max'_mem (Emitter.actualUses F (we v))
        (Emitter.actualUses_nonempty F (we v))
  · rintro ⟨a,b,ha,hb,ha',hb'⟩
    have haj : Fin.cast ht a ≤ Fin.cast ht j := ha'
    have hjb : Fin.cast ht j ≤ Fin.cast ht b := hb'
    exact ⟨(min'_le _ _ ((hits _).mpr ha)).trans haj,hjb.trans (le_max' _ _ ((hits _).mpr hb))⟩

#print axioms numeric_interval_bridge

end WidthPaper.FinalEmitter
