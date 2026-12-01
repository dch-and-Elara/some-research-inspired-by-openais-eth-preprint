import TailFields

namespace WidthPaper.FinalTail

open Emitter

@[simp] theorem mem_dedup {A : Type} [BEq A] [LawfulBEq A] (v : A) (xs : List A) :
    v ∈ xs.eraseDups ↔ v ∈ xs := by
  cases xs with
  | nil => simp
  | cons x xs =>
    rw [List.eraseDups_cons,List.mem_cons,mem_dedup]
    simp
    tauto
termination_by xs.length
decreasing_by exact Nat.lt_succ_of_le (List.length_filter_le _ _)

theorem mem_orderedEdges (e : RawEdge) (es : List RawEdge) :
    e ∈ orderedEdges es ↔ e ∈ es := by
  simp [orderedEdges,List.mem_mergeSort]

theorem mem_broadcast (b global : List Nat) (i : Nat) :
    i ∈ (b++global).eraseDups.mergeSort (· ≤ ·) ↔ i ∈ b ∨ i ∈ global := by
  simp [List.mem_mergeSort]

theorem mem_ids (a n i : Nat) : i ∈ ids a n ↔ a ≤ i ∧ i < a+n := by
  simp only [ids,List.mem_map,List.mem_range]
  constructor
  · rintro ⟨j,hj,rfl⟩
    omega
  · intro h
    exact ⟨i-a,by omega,by omega⟩

@[simp] theorem ids_length (a n : Nat) : (ids a n).length = n := by simp [ids]

theorem mem_rectEdges (e : RawEdge) (a : Nat) (l r : List Nat) :
    e ∈ rectEdges a l r ↔
      e = positiveEdge a (a+1) ∨ e = positiveEdge (a+1) (a+2) ∨
      (∃ u ∈ l, e = positiveEdge u a) ∨ (∃ v ∈ r, e = positiveEdge (a+2) v) := by
  simp only [rectEdges,List.mem_append,List.mem_cons,List.not_mem_nil,or_false,List.mem_map]
  constructor
  · rintro (((h | h) | ⟨u,hu,h⟩) | ⟨v,hv,h⟩)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl ⟨u,hu,h.symm⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨v,hv,h.symm⟩))
  · rintro (h | h | ⟨u,hu,h⟩ | ⟨v,hv,h⟩)
    · exact Or.inl (Or.inl (Or.inl h))
    · exact Or.inl (Or.inl (Or.inr h))
    · exact Or.inl (Or.inr ⟨u,hu,h.symm⟩)
    · exact Or.inr ⟨v,hv,h.symm⟩

/-- Edges include both internal links of every physical rectangle and
its two incidence lists, using its real consecutive bank position. -/
theorem mem_rectWrite (e : RawEdge) (a : Nat) (ps : List (List Nat × List Nat)) :
    e ∈ rectWrite a ps ↔
      ∃ i : Fin ps.length, e ∈ rectEdges (a+3*i.val) (ps.get i).1 (ps.get i).2 := by
  induction ps generalizing a with
  | nil => simp [rectWrite]
  | cons p ps ih =>
    obtain ⟨l,r⟩ := p
    simp only [rectWrite,List.mem_append,ih]
    constructor
    · rintro (h | ⟨i,h⟩)
      · exact ⟨⟨0,by simp⟩,by simpa only [Nat.mul_zero,Nat.add_zero,List.get_cons_zero] using h⟩
      · refine ⟨i.succ,?_⟩
        have he : a+3*i.succ.val = a+3+3*i.val := by simp only [Fin.val_succ]; omega
        simpa only [he,List.get_cons_succ] using h
    · rintro ⟨i,hi⟩
      refine Fin.cases ?_ (fun j => ?_) i hi
      · intro h
        exact Or.inl (by simpa only [Fin.val_zero,Nat.mul_zero,Nat.add_zero,List.get_cons_zero] using h)
      · intro h
        have he : a+3*j.succ.val = a+3+3*j.val := by simp only [Fin.val_succ]; omega
        exact Or.inr ⟨j,by simpa only [he,List.get_cons_succ] using h⟩

theorem mem_outerEdges (e : RawEdge) (a top r : Nat) :
    e ∈ outerEdges a top r ↔ ∃ i < r, ∃ j < top, j ≠ a+i ∧ e = positiveEdge j (top+i) := by
  unfold outerEdges
  simp only [List.mem_flatMap,List.mem_range,List.mem_map,List.mem_filter, bne_iff_ne, ne_eq]
  constructor
  · rintro ⟨i,hi,j,⟨hj,hj'⟩,he⟩
    exact ⟨i,hi,j,hj,hj',he.symm⟩
  · rintro ⟨i,hi,j,hj,hj',he⟩
    exact ⟨i,hi,j,⟨hj,hj'⟩,he.symm⟩

theorem left_bitRect (marks hs : List Nat) (j : Nat) (b : Bool) (v : Nat) :
    v ∈ (bitRect marks hs j b).1 ↔
      ∃ i : Nat, marks[i]? = some v ∧ i.testBit j = b := by
  simp only [bitRect,List.mem_map,List.mem_filter,beq_iff_eq]
  constructor
  · rintro ⟨⟨_,i⟩,⟨hi,hbit⟩,rfl⟩
    exact ⟨i,List.mk_mem_zipIdx_iff_getElem?.mp hi,hbit⟩
  · rintro ⟨i,hi,hbit⟩
    exact ⟨(v,i),⟨List.mk_mem_zipIdx_iff_getElem?.mpr hi,hbit⟩,rfl⟩

theorem right_bitRect (marks hs : List Nat) (j : Nat) (b : Bool) (v : Nat) :
    v ∈ (bitRect marks hs j b).2 ↔
      ∃ i : Nat, hs[i]? = some v ∧ i.testBit j ≠ b := by
  simp only [bitRect,List.mem_map,List.mem_filter,bne_iff_ne]
  constructor
  · rintro ⟨⟨_,i⟩,⟨hi,hbit⟩,rfl⟩
    exact ⟨i,List.mk_mem_zipIdx_iff_getElem?.mp hi,hbit⟩
  · rintro ⟨i,hi,hbit⟩
    exact ⟨(v,i),⟨List.mk_mem_zipIdx_iff_getElem?.mpr hi,hbit⟩,rfl⟩

#print axioms mem_rectWrite
#print axioms mem_outerEdges
#print axioms mem_broadcast
#print axioms left_bitRect
#print axioms right_bitRect

end WidthPaper.FinalTail
