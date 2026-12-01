import ReductionGadget

set_option autoImplicit false

namespace WidthPaper.ReductionComplete

open Finset CNFTrace CNFCompiler CrownCompose Emitter FinalTail FinalEmitter

theorem gadget_presents {a m p : Nat} (h : 3*m ≤ a) :
    let hs := helperIds a m
    let start := a+p+hs.length
    let rs := actualRects (ids (a+p) hs.length) hs (publicIds m ++ ids a p)
    Presents (fun i => (firstAddress (p := p) h i).val)
      firstGadget (rectWrite start rs) := by
  dsimp only
  let hs := helperIds a m
  let start := a+p+hs.length
  let rs := actualRects (ids (a+p) hs.length) hs (publicIds m ++ ids a p)
  let lookup (q : Rect hs.length) : Fin rs.length :=
    (rectNumber hs.length q).cast (actualRects_length ..).symm
  have lookup_surj : Function.Surjective lookup := by
    intro i
    have he : rs.length = 1+2*Nat.clog 2 hs.length := actualRects_length ..
    exact ⟨(rectNumber hs.length).symm (i.cast he),by simp [lookup]⟩
  let e := firstAddress (p := p) h
  let addr (u : CrownGadget.CrownVertex hs.length (Fin m ⊕ Fin p)) :=
    Sum.elim (fun i => a+p+i.val) (fun j => (baseAddress h j).val) u
  have left (q : Rect hs.length) (v : CrownGadget.CrownVertex hs.length (Fin m ⊕ Fin p)) :
      v ∈ (CrownGadget.crownRectangles _ _ q).left ↔ addr v ∈ (rs.get (lookup q)).1 :=
    rectangle_left_address h q v
  have right (q : Rect hs.length) (v : CrownGadget.CrownVertex hs.length (Fin m ⊕ Fin p)) :
      v ∈ (CrownGadget.crownRectangles _ _ q).right ↔ addr v ∈ (rs.get (lookup q)).2 :=
    rectangle_right_address h q v
  have hit (u : Nat) (hu : u < start) : ∃ v, addr v = u := by
    let v := (boundaryAddress (p := p) h).symm ⟨u,hu⟩
    have eq : (boundaryAddress (p := p) h v).val = u := by simp [v]
    have en : (boundaryAddress (p := p) h v).val = addr v := by cases v <;> rfl
    exact ⟨v,en.symm.trans eq⟩
  have rectBound (q : Rect hs.length) :
      ∀ v ∈ (rs.get (lookup q)).1 ++ (rs.get (lookup q)).2, v < start := by
    intro v hv
    have eq := actualRects_at (ids (a+p) hs.length) hs (publicIds m ++ ids a p) q
    change rs[(lookup q).val] = _ at eq
    change v ∈ rs[(lookup q).val].1 ++ rs[(lookup q).val].2 at hv
    rw [eq] at hv
    cases q with
    | none =>
      simp only [List.mem_append] at hv
      rcases hv with hm | hp | hp
      · exact ((mem_ids ..).mp hm).2
      · exact (publicIds_mem hp).trans_le (by dsimp [start]; omega)
      · exact (((mem_ids ..).mp hp).2).trans_le (Nat.le_add_right ..)
    | some w =>
      rcases List.mem_append.mp hv with hm | hh
      · obtain ⟨i,hi,_⟩ := (left_bitRect ..).mp hm
        exact ((mem_ids ..).mp (List.mem_of_getElem? hi)).2
      · obtain ⟨i,hi,_⟩ := (right_bitRect ..).mp hh
        have hlt : v < a := List.mem_range.mp (List.mem_filter.mp (List.mem_of_getElem? hi)).1
        exact hlt.trans_le (by dsimp [start]; omega)
  have atOld (u : CrownGadget.CrownVertex hs.length (Fin m ⊕ Fin p)) :
      (e (.inl u)).val = addr u := firstAddress_old h u
  have atSlot (q : Rect hs.length) (j : Fin 3) :
      (e (.inr (q,j))).val = start+3*(lookup q).val+j.val := firstAddress_slot h q j
  intro raw
  change raw ∈ rectWrite start rs ↔ _
  rw [mem_rectWrite]
  constructor
  · rintro ⟨i,hi⟩
    obtain ⟨q,rfl⟩ := lookup_surj i
    rcases (mem_rectEdges ..).mp hi with rfl | rfl | ⟨v,hv,rfl⟩ | ⟨v,hv,rfl⟩
    · refine ⟨_,(gadget_mem ..).mpr (.firstLink q),?_⟩
      rw [imageEdge,atSlot,atSlot]; rfl
    · refine ⟨_,(gadget_mem ..).mpr (.secondLink q),?_⟩
      rw [imageEdge,atSlot,atSlot]
      rfl
    · obtain ⟨x,hx⟩ := hit v (rectBound q _ (List.mem_append_left _ hv))
      refine ⟨_,(gadget_mem ..).mpr (.fromLeft q x ((left q x).mpr (hx ▸ hv))),?_⟩
      rw [imageEdge,atOld,atSlot,hx]
      rfl
    · obtain ⟨x,hx⟩ := hit v (rectBound q _ (List.mem_append_right _ hv))
      refine ⟨_,(gadget_mem ..).mpr (.toRight q x ((right q x).mpr (hx ▸ hv))),?_⟩
      rw [imageEdge,atSlot,atOld,hx]
      rfl
  · rintro ⟨⟨u,v⟩,hmem,rfl⟩
    have hg := (gadget_mem u v).mp hmem
    cases hg with
    | fromLeft q x hx =>
      refine ⟨lookup q,(mem_rectEdges ..).mpr (Or.inr (Or.inr (Or.inl ⟨_,(left q x).mp hx,?_⟩)))⟩
      rw [imageEdge,atOld,atSlot]
      rfl
    | firstLink q =>
      exact ⟨lookup q,(mem_rectEdges ..).mpr (Or.inl (by rw [imageEdge,atSlot,atSlot]; rfl))⟩
    | secondLink q =>
      exact ⟨lookup q,(mem_rectEdges ..).mpr (Or.inr (Or.inl (by
        rw [imageEdge,atSlot,atSlot]; rfl)))⟩
    | toRight q v hv =>
      refine ⟨lookup q,(mem_rectEdges ..).mpr (Or.inr (Or.inr (Or.inr ⟨_,(right q v).mp hv,?_⟩)))⟩
      rw [imageEdge,atSlot,atOld]
      rfl

#print axioms gadget_presents

end WidthPaper.ReductionComplete


