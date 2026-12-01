import ReductionTailAddress

set_option autoImplicit false

namespace WidthPaper.ReductionComplete

open Finset CNFTrace CNFCompiler CrownCompose Emitter FinalTail FinalEmitter

open private CrownGadget.allMarkers CrownGadget.otherOriginals
  CrownGadget.markersAt CrownGadget.auxiliariesAt from Cover in
theorem rectangle_left_address {a m p : Nat} (h : 3*m ≤ a)
    (q : Rect (helperIds a m).length)
    (v : CrownGadget.CrownVertex (helperIds a m).length (Fin m ⊕ Fin p)) :
    let bs := actualRects (ids (a+p) (helperIds a m).length)
      (helperIds a m) (publicIds m ++ ids a p)
    let atV : CrownGadget.CrownVertex (helperIds a m).length (Fin m ⊕ Fin p) → Nat :=
      Sum.elim (fun i => a+p+i.val) (fun i => (baseAddress h i).val)
    v ∈ (CrownGadget.crownRectangles _ _ q).left ↔
      atV v ∈ (bs[(rectNumber _ q).val]'(by rw [actualRects_length]; exact (rectNumber _ q).isLt)).1 := by
  classical
  dsimp only
  rw [actualRects_at]
  cases q with
  | none =>
    change v ∈ CrownGadget.allMarkers ↔ _ 
    rw [show (ids (a+p) (helperIds a m).length,publicIds m ++ ids a p).1 =
      ids (a+p) (helperIds a m).length from rfl]
    rcases v with i | w
    · simp [CrownGadget.allMarkers,mem_ids,i.isLt]
    · have hl := (baseAddress (p := p) h w).isLt
      simp [CrownGadget.allMarkers,mem_ids,show ¬ a+p ≤ (baseAddress (p := p) h w).val by omega]
  | some t =>
    obtain ⟨j,b⟩ := t
    change v ∈ CrownGadget.markersAt j b ↔ _
    rw [left_bitRect]
    simp only [CrownGadget.markersAt,mem_image,mem_filter,mem_univ,true_and]
    constructor
    · rintro ⟨i,hi,rfl⟩
      exact ⟨i.val,by simp [ids],hi⟩
    · rintro ⟨i,hi,hbit⟩
      obtain ⟨pos,val⟩ := List.getElem?_eq_some_iff.mp hi
      have hi' : i < (helperIds a m).length := by simpa using pos
      simp only [ids,List.getElem_map,List.getElem_range] at val
      rcases v with k | w
      · have eq : (⟨i,hi'⟩ : Fin (helperIds a m).length) = k := Fin.ext (by change a+p+i = a+p+k.val at val; change i = k.val; omega)
        exact ⟨⟨i,hi'⟩,hbit,congrArg Sum.inl eq⟩
      · have hw := (baseAddress (p := p) h w).isLt
        change a+p+i = (baseAddress (p := p) h w).val at val
        omega

open private CrownGadget.allMarkers CrownGadget.otherOriginals
  CrownGadget.markersAt CrownGadget.auxiliariesAt from Cover in
theorem rectangle_right_address {a m p : Nat} (h : 3*m ≤ a)
    (q : Rect (helperIds a m).length)
    (v : CrownGadget.CrownVertex (helperIds a m).length (Fin m ⊕ Fin p)) :
    let bs := actualRects (ids (a+p) (helperIds a m).length)
      (helperIds a m) (publicIds m ++ ids a p)
    let atV : CrownGadget.CrownVertex (helperIds a m).length (Fin m ⊕ Fin p) → Nat :=
      Sum.elim (fun i => a+p+i.val) (fun i => (baseAddress h i).val)
    v ∈ (CrownGadget.crownRectangles _ _ q).right ↔
      atV v ∈ (bs[(rectNumber _ q).val]'(by rw [actualRects_length]; exact (rectNumber _ q).isLt)).2 := by
  classical
  dsimp only
  rw [actualRects_at]
  cases q with
  | none =>
    change v ∈ CrownGadget.otherOriginals ↔ _ ∈ publicIds m ++ ids a p
    rw [List.mem_append,mem_ids]
    rcases v with i | i
    · have hn : a+p+i.val ∉ publicIds m := by
        intro h'
        have := publicIds_mem h'
        omega
      simp [CrownGadget.otherOriginals,hn]
    · rcases i with i | i
      · rw [show (Sum.elim (fun i : Fin (helperIds a m).length => a+p+i.val)
              (fun i => (baseAddress (p := p) h i).val) (Sum.inr (Sum.inl i))) =
            helperNumber a m i by rfl]
        have hh := (helperNumber_range a m _).mp ⟨i,rfl⟩
        simp [CrownGadget.otherOriginals,hh.2,show ¬ a ≤ helperNumber a m i by omega]
      · rcases i with i | i
        · rw [show (Sum.elim (fun i : Fin (helperIds a m).length => a+p+i.val)
              (fun i => (baseAddress (p := p) h i).val) (Sum.inr (Sum.inr (Sum.inl i)))) = 3*i.val by rfl]
          exact iff_of_true (by simp [CrownGadget.otherOriginals])
            (Or.inl ((publicNumber_range ..).mpr ⟨i,rfl⟩))
        · exact iff_of_true (by simp [CrownGadget.otherOriginals])
            (Or.inr ⟨by change a ≤ a+i.val; omega,by change a+i.val < a+p; have := i.isLt; omega⟩)
  | some t =>
    obtain ⟨j,b⟩ := t
    change v ∈ CrownGadget.auxiliariesAt j (!b) ↔ _
    rw [right_bitRect]
    simp only [CrownGadget.auxiliariesAt,mem_image,mem_filter,mem_univ,true_and]
    constructor
    · rintro ⟨i,hi,rfl⟩
      refine ⟨i.val,?_ ,?_⟩
      · exact List.getElem?_eq_getElem i.isLt
      · cases b <;> simpa using hi
    · rintro ⟨i,hi,hbit⟩
      obtain ⟨pos,hval⟩ := List.getElem?_eq_some_iff.mp hi
      let ii : Fin (helperIds a m).length := ⟨i,pos⟩
      have hh : helperNumber a m ii = _ := hval
      have range := (helperNumber_range a m _).mp ⟨ii,rfl⟩
      rcases v with k | w
      · change helperNumber a m ii = a+p+k.val at hh
        omega
      · rcases w with k | k
        · have he : ii = k := helperNumber_injective _ _ hh
          exact ⟨ii,by cases b <;> simpa using hbit,congrArg (Sum.inr ∘ Sum.inl) he⟩
        · rcases k with k | k
          · have he : helperNumber a m ii = 3*k.val := hh
            exact False.elim (range.2 ((publicNumber_range ..).mpr ⟨k,he⟩))
          · change helperNumber a m ii = a+k.val at hh
            omega

#print axioms rectangle_left_address
#print axioms rectangle_right_address

end WidthPaper.ReductionComplete




