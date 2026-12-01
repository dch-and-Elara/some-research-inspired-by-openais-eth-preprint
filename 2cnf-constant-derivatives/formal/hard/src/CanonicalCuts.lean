import RowSchedule

open CNFTrace CNFCompiler Finset

namespace WidthPaper.FinalEmitter

private theorem live_row_or_fallback {I C : Type} [Fintype I] [Fintype C] [DecidableEq I]
    (clause : C → CNFCompiler.Clause I) (row : C ≃ Fin (Fintype.card C)) (wire : I ≃ Fin n)
    (j : Fin (Fintype.card C+n)) {v : I} (hv : v ∈ gateLive clause row wire j) :
    j.val = Fintype.card C+(wire v).val ∨
    ∃ a b : C, (row a).val ≤ j.val ∧ j.val ≤ (row b).val ∧
      (∃ f, (v,f) ∈ clause a) ∧ (∃ f, (v,f) ∈ clause b) := by
  obtain ⟨lo,hi,hl,hh,hlo,hhi⟩ := (cutoff_live clause row wire v j).mp hv
  unfold gateUses at hl hh
  dsimp only at hl hh
  split at hl
  next hm =>
    rw [if_pos hm] at hh
    have extract (i : Fin (Fintype.card C+n)) (h : i ∈ (univ.filter fun j =>
        if h : j.val < Fintype.card C then
          decide (v ∈ (clause (row.symm ⟨j.val,h⟩)).image Prod.fst)
        else false)) :
        ∃ r : C, (row r).val = i.val ∧ ∃ f, (v,f) ∈ clause r := by
      have hi := (mem_filter.mp h).2
      split at hi
      next hr =>
        refine ⟨row.symm ⟨i.val,hr⟩,by simp,?_⟩
        obtain ⟨⟨w,f⟩,hf,hw⟩ := mem_image.mp (of_decide_eq_true hi)
        change w = v at hw
        exact ⟨f,hw ▸ hf⟩
      next => contradiction
    obtain ⟨a,ha,ha'⟩ := extract lo hl
    obtain ⟨b,hb,hb'⟩ := extract hi hh
    exact Or.inr ⟨a,b,ha ▸ hlo,hb ▸ hhi,ha',hb'⟩
  next hm =>
    rw [if_neg hm] at hh
    have h₁ := congrArg Fin.val (mem_singleton.mp hl)
    have h₂ := congrArg Fin.val (mem_singleton.mp hh)
    apply Or.inl
    change lo.val ≤ j.val at hlo
    change j.val ≤ hi.val at hhi
    change lo.val = Fintype.card C+(wire v).val at h₁
    change hi.val = Fintype.card C+(wire v).val at h₂
    omega

private theorem future_use {I : Type} [DecidableEq I] {t : Table I} {pin : Register I}
    {j v : Nat} (z : Fin t.length) (hz : j ≤ z.val)
    (hv : Sum.inr v ∈ (t.get z).scope) :
    v ∈ privateNeeded (t.drop j) (privateRefs pin) := by
  apply List.mem_append_left
  apply List.mem_flatMap.mpr
  refine ⟨t.get z,?_,(privateUses_scope _ _).mpr hv⟩
  let r : Fin (t.drop j).length := ⟨z.val-j,by
    have := z.isLt
    simp only [List.length_drop]
    omega⟩
  have hget : (t.drop j).get r = t.get z := by
    simp only [List.get_eq_getElem,List.getElem_drop]
    congr 1
    dsimp [r]
    omega
  rw [← hget]
  exact List.get_mem ..

/-- The live-set certificate is transferred to the identical sorted clause
hosts used by the existing interval decomposition. Pin and fallback times
are accounted for independently. -/
theorem net_live_bound {I : Type} [Fintype I] [DecidableEq I] (c : Checked I)
    (rank : I → Nat) {B : Nat} (hB : 1 ≤ B)
    (hcut : ∀ j < c.table.length, ∃ D : Finset (Register I), D.card ≤ B ∧ ∀ v,
      Sum.elim (PublicSpan c.table j) (PrivateSpan c.table c.result j) v → v ∈ D)
    (hpin : internal c.result) :
    let rs := orderByKey (gateClauseRank c)
    let ws := orderByKey (Sum.elim rank (fun j : Fin c.table.length => Fintype.card I+j.val))
    ∀ j, (gateLive (gateCNF c.gates c.out) rs ws j).card ≤ B := by
  classical
  dsimp only
  let rs := orderByKey (gateClauseRank c)
  let ws := orderByKey (Sum.elim rank (fun j : Fin c.table.length => Fintype.card I+j.val))
  let C := Fintype.card (GateClauseIndex c.gates)
  intro j
  let V := gateLive (gateCNF c.gates c.out) rs ws j
  have occ {v} (hv : v ∈ V) : j.val = C+(ws v).val ∨
      ∃ a b : GateClauseIndex c.gates, (rs a).val ≤ j.val ∧ j.val ≤ (rs b).val ∧
      (∃ f, (v,f) ∈ gateCNF c.gates c.out a) ∧ (∃ f, (v,f) ∈ gateCNF c.gates c.out b) :=
    live_row_or_fallback _ _ _ _ hv
  by_cases hj : j.val < C
  · let mid := rs.symm ⟨j.val,hj⟩
    have hmid : (rs mid).val = j.val := by simp [mid]
    have nbr (v) (hv : v ∈ V) :
        ∃ a b : GateClauseIndex c.gates, rowGate c a ≤ rowGate c mid ∧
          rowGate c mid ≤ rowGate c b ∧
          (∃ f, (v,f) ∈ gateCNF c.gates c.out a) ∧
          (∃ f, (v,f) ∈ gateCNF c.gates c.out b) := by
      rcases occ hv with he | ⟨a,b,ha,hb,hoa,hob⟩
      · omega
      refine ⟨a,b,row_key_mono_gate c _ _ ?_,row_key_mono_gate c _ _ ?_,hoa,hob⟩
      · have hle : rs a ≤ rs mid := by change (rs a).val ≤ (rs mid).val; omega
        simpa [rs,Function.comp_def] using order_key_mono (gateClauseRank c) hle
      · have hle : rs mid ≤ rs b := by change (rs mid).val ≤ (rs b).val; omega
        simpa [rs,Function.comp_def] using order_key_mono (gateClauseRank c) hle
    by_cases hg : rowGate c mid < c.table.length
    · obtain ⟨D,hd,hD⟩ := hcut (rowGate c mid) hg
      let f : (I ⊕ Fin c.table.length) ↪ Register I := ⟨eraseWire,by
        intro x y he
        cases x <;> cases y <;> simp [eraseWire,Fin.ext_iff] at he ⊢ <;> exact he⟩
      rw [← card_map f (s := V)]
      apply le_trans (card_le_card (t := D) ?_) hd
      intro w hw
      obtain ⟨v,hv,rfl⟩ := mem_map.mp hw
      obtain ⟨a,b,ha,hb,⟨sa,hsa⟩,⟨sb,hsb⟩⟩ := nbr v hv
      have oa := row_occurrence c a hsa
      have ob := row_occurrence c b hsb
      apply hD
      rcases a with ⟨a,ar⟩ | ⟨⟩
      · change a.val ≤ rowGate c mid at ha
        cases v with
        | inl v =>
          rcases b with ⟨b,br⟩ | ⟨⟩
          · change rowGate c mid ≤ b.val at hb
            rcases oa with h | hoa
            · contradiction
            rcases ob with h | hob
            · contradiction
            exact ⟨a,b,ha,hb,hoa,hob⟩
          · obtain ⟨r,hr⟩ := hpin
            change Sum.inl v = c.result at ob
            rw [hr] at ob
            contradiction
        | inr v =>
          have va : v.val ≤ a.val := by
            rcases oa with h | hoa
            · exact (Sum.inr.inj h).le
            · exact (c.valid a v.val hoa).le
          change PrivateSpan c.table c.result (rowGate c mid) v.val
          refine ⟨va.trans ha,?_⟩
          by_cases he : v.val = rowGate c mid
          · exact Or.inl he
          apply Or.inr
          rcases b with ⟨b,br⟩ | ⟨⟩
          · change rowGate c mid ≤ b.val at hb
            rcases ob with he' | hob
            · have h' := Sum.inr.inj he'
              omega
            · exact future_use b hb hob
          · apply List.mem_append_right
            change Sum.inr v.val = c.result at ob
            simp [← ob,privateRefs]
      · exact False.elim (Nat.not_le_of_gt hg ha)
    · have hall : V ⊆ {c.out} := by
        intro v hv
        obtain ⟨_,b,_,hb,_,⟨s,hs⟩⟩ := nbr v hv
        rcases b with ⟨b,br⟩ | ⟨⟩
        · change rowGate c mid ≤ b.val at hb
          exact False.elim ((Nat.not_lt_of_ge (hb.trans' (Nat.le_of_not_gt hg))) b.isLt)
        · exact mem_singleton.mpr (congrArg Prod.fst (mem_singleton.mp hs))
      exact (card_le_card hall).trans (by simpa only [card_singleton] using hB)
  · apply le_trans (card_le_one.mpr ?_) hB
    intro a ha b hb
    have ea : j.val = C+(ws a).val := (occ ha).resolve_right (by
      rintro ⟨_,r,_,hr,_,_⟩
      have hh := (rs r).isLt
      omega)
    have eb : j.val = C+(ws b).val := (occ hb).resolve_right (by
      rintro ⟨_,r,_,hr,_,_⟩
      have hh := (rs r).isLt
      omega)
    exact ws.injective (Fin.ext (by omega))

end WidthPaper.FinalEmitter
