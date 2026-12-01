import ReductionRawCover

set_option autoImplicit false

namespace WidthPaper.ReductionComplete

open Emitter FinalTail

private theorem append_band {xs ys : List (List Nat)} {a b : Nat}
    (hx : ∀ l ∈ xs, ∀ v ∈ l, v < a) (hy : ∀ l ∈ ys, ∀ v ∈ l, v < b) :
    ∀ l ∈ xs ++ ys, ∀ v ∈ l, v < max a b := by
  intro l hl v hv
  rcases List.mem_append.mp hl with h | h
  · exact (hx l h v hv).trans_le (Nat.le_max_left ..)
  · exact (hy l h v hv).trans_le (Nat.le_max_right ..)

private theorem contiguous_band {xs ys : List (List Nat)} (a : Nat)
    (hx : Contiguous xs) (hy : Contiguous ys)
    (upper : ∀ l ∈ xs, ∀ v ∈ l, v < a)
    (lower : ∀ l ∈ ys, ∀ v ∈ l, a ≤ v) : Contiguous (xs ++ ys) :=
  contiguous_append hx hy (fun b hb b' hb' v hv hv' =>
    (Nat.not_le_of_lt (upper b hb v hv)) (lower b' hb' v hv'))

private theorem path_above {a n : Nat} (l : List Nat) (h : l ∈ pathBags a n)
    (v : Nat) (hv : v ∈ l) : a ≤ v :=
  ((mem_ids ..).mp ((pathBag_members h).2 v hv)).1

private theorem path_below {a n : Nat} (l : List Nat) (h : l ∈ pathBags a n)
    (v : Nat) (hv : v ∈ l) : v < a+n :=
  ((mem_ids ..).mp ((pathBag_members h).2 v hv)).2

private theorem marker_band {a n : Nat} (l : List Nat)
    (h : l ∈ (ids a n).map (fun v => [v])) (v : Nat) (hv : v ∈ l) :
    a ≤ v ∧ v < a+n := by
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp h
  have eq : v = j := by simpa using hv
  exact (mem_ids ..).mp (eq ▸ hj)

private theorem marker_contiguous (a n : Nat) :
    Contiguous ((ids a n).map (fun v => [v])) := by
  intro v i j k hi hj hk hij hjk hvi hvk
  simp only [List.getElem_map,ids,List.getElem_range,List.mem_singleton] at hvi hvk ⊢
  omega

/-- The actual decoded lists have covering and interval properties. -/
theorem tail_covers (g : RawLayout) (inputs n : Nat) (z : Bool) (h : RawCovers g)
    (hb : bounded g) (hin : 3*inputs ≤ g.n) : RawCovers (tailFields g inputs n z) := by
  unfold tailFields
  dsimp only
  generalize padding g inputs = pad
  let a := g.n+pad
  let hs := helperIds a inputs
  let p := payloadSize z n
  let marks := ids (a+p) hs.length
  let atRect := a+p+hs.length
  let rects := (marks,publicIds inputs ++ ids a p) :: bitRects marks hs (List.range (Nat.clog 2 hs.length))
  let r := 3*rects.length
  let second := atRect+r
  let p' := payloadSize z (2*hs.length+n)
  let top := second+p'
  let all := ids atRect r ++ ids top r
  let b₁ := g.bags.toList ++ pathBags g.n pad
  let b₂ := b₁ ++ pathBags a p
  let b₃ := b₂ ++ marks.map (fun v => [v])
  let bs := b₃ ++ pathBags second p'
  have bp : 0 < p' := by dsimp [p',payloadSize]; split <;> omega
  have nonempty : ∃ l, l ∈ bs := by
    have hlen := pathBags_count second p'
    have ht : 0 < (pathBags second p').length := by omega
    exact ⟨(pathBags second p')[0],List.mem_append_right _ (List.getElem_mem ht)⟩
  have c₁ : Contiguous b₁ := contiguous_band g.n h.interval (pathBags_contiguous g.n pad) hb.2 path_above
  have u₁ : ∀ l ∈ b₁, ∀ v ∈ l, v < a := by
    simpa [b₁,a,Nat.max_eq_right (Nat.le_add_right g.n pad)] using append_band hb.2
      (path_below (a := g.n) (n := pad))
  have c₂ : Contiguous b₂ := contiguous_band a c₁ (pathBags_contiguous a p) u₁ path_above
  have u₂ : ∀ l ∈ b₂, ∀ v ∈ l, v < a+p := by
    simpa [b₂,Nat.max_eq_right (Nat.le_add_right a p)] using append_band u₁ (path_below (a := a) (n := p))
  have c₃ : Contiguous b₃ :=
    contiguous_band (a+p) c₂ (marker_contiguous (a+p) hs.length) u₂ (fun l h v hv => (marker_band l h v hv).1)
  have u₃ : ∀ l ∈ b₃, ∀ v ∈ l, v < atRect := by
    simpa [b₃,atRect,Nat.max_eq_right (Nat.le_add_right (a+p) hs.length)] using
      append_band u₂ (fun l (h : l ∈ marks.map (fun v => [v])) v hv => (marker_band l h v hv).2)
  have cbs : Contiguous bs := contiguous_band second c₃ (pathBags_contiguous second p')
    (fun l h v hv => (u₃ l h v hv).trans_le (Nat.le_add_right atRect r)) path_above

  have hit (v : Nat) (hv : v < top+r) : v ∈ all ∨ ∃ l ∈ bs, v ∈ l := by
    by_cases hA : v < g.n
    · rcases h.vertex v hA with ⟨l,hl,hm⟩
      exact Or.inr ⟨l,by simp only [bs,b₃,b₂,b₁,List.mem_append]; tauto,hm⟩
    by_cases hB : v < a
    · rcases pathBags_vertex (by omega : g.n ≤ v) (by exact hB) with ⟨l,hl,hm⟩
      exact Or.inr ⟨l,by simp only [bs,b₃,b₂,b₁,List.mem_append]; tauto,hm⟩
    by_cases hC : v < a+p
    · rcases pathBags_vertex (by omega : a ≤ v) hC with ⟨l,hl,hm⟩
      exact Or.inr ⟨l,by simp only [bs,b₃,b₂,b₁,List.mem_append]; tauto,hm⟩
    by_cases hD : v < atRect
    · have hm : v ∈ marks := (mem_ids ..).mpr ⟨by omega,hD⟩
      exact Or.inr ⟨[v],by simp only [bs,b₃,List.mem_append]; exact Or.inl (Or.inr
        (List.mem_map.mpr ⟨v,hm,rfl⟩)),by simp⟩
    by_cases hE : v < second
    · exact Or.inl (List.mem_append_left _ ((mem_ids ..).mpr ⟨by omega,hE⟩))
    by_cases hF : v < top
    · rcases pathBags_vertex (by omega : second ≤ v) hF with ⟨l,hl,hm⟩
      exact Or.inr ⟨l,List.mem_append_right _ hl,hm⟩
    · exact Or.inl (List.mem_append_right _ ((mem_ids ..).mpr ⟨by omega,hv⟩))

  let added (l : List Nat) := (l++all).eraseDups.mergeSort (· ≤ ·)
  have inAdded (l : List Nat) (hl : l ∈ bs) : added l ∈ broadcast all bs :=
    List.mem_map.mpr ⟨l,hl,rfl⟩
  have lift (u v : Nat) (l : List Nat) (hl : l ∈ bs) (hu : u ∈ l ∨ u ∈ all)
      (hv : v ∈ l ∨ v ∈ all) :
      ∃ l ∈ broadcast all bs, (positiveEdge u v).1.1 ∈ l ∧ (positiveEdge u v).2.1 ∈ l := by
    refine ⟨added l,inAdded l hl,?_⟩
    have huu := (mem_broadcast l all u).mpr hu
    have hvv := (mem_broadcast l all v).mpr hv
    rcases le_total u v with he | he
    · simpa only [positiveEdge,Nat.min_eq_left he,Nat.max_eq_right he] using And.intro huu hvv
    · simpa only [positiveEdge,Nat.min_eq_right he,Nat.max_eq_left he] using And.intro hvv huu
  have oneGlobal (u v : Nat) (hu : u < top+r) (hv : v ∈ all) :
      ∃ l ∈ broadcast all bs, (positiveEdge u v).1.1 ∈ l ∧ (positiveEdge u v).2.1 ∈ l := by
    rcases hit u hu with ha | ⟨l,hl,hm⟩
    · obtain ⟨l,hl⟩ := nonempty
      exact lift u v l hl (Or.inr ha) (Or.inr hv)
    · exact lift u v l hl (Or.inl hm) (Or.inr hv)
  have reverseEdge (u v : Nat) : positiveEdge u v = positiveEdge v u := by
    simp [positiveEdge,Nat.min_comm,Nat.max_comm]
  have pathEdge (a' n' : Nat) (sub : ∀ l ∈ pathBags a' n', l ∈ bs)
      (e : RawEdge) (hm : e ∈ (pathPairs a' n').map fun (u,v) => positiveEdge u v) :
      ∃ l ∈ broadcast all bs, e.1.1 ∈ l ∧ e.2.1 ∈ l := by
    obtain ⟨⟨u,v⟩,hp,rfl⟩ := List.mem_map.mp hm
    obtain ⟨l,hl,hu,hv⟩ := pathBags_edge hp
    exact lift u v l (sub l hl) (Or.inl hu) (Or.inl hv)
  have hrr (i : Fin rects.length) (j : Nat) (hj : j < 3) : atRect+3*i.val+j ∈ all := by
    have hI := i.isLt
    exact List.mem_append_left _ ((mem_ids ..).mpr ⟨by omega,by dsimp [r]; omega⟩)
  have ends (q : List Nat × List Nat) (hq : q ∈ rects) (v : Nat) (hv : v ∈ q.1 ++ q.2) :
      v < atRect := by
    have hm (i) (h : i ∈ marks) := ((mem_ids ..).mp h).2
    have hh (i) (h : i ∈ hs) : i < atRect :=
      ((List.mem_range.mp (List.mem_filter.mp h).1 : i < a)).trans_le (by dsimp [atRect]; omega)
    rcases List.mem_cons.mp hq with eq | hb'
    · subst q
      simp only [List.mem_append] at hv
      rcases hv with h | h | h
      · exact hm v h
      · exact (publicIds_mem h).trans_le (by dsimp [atRect,a]; omega)
      · exact (((mem_ids ..).mp h).2).trans_le (by dsimp [atRect]; omega)
    · obtain ⟨j,_,hj⟩ := List.mem_flatMap.mp hb'
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
      have step (b : Bool) (eq : q = bitRect marks hs j b) : v < atRect := by
        subst q
        rcases List.mem_append.mp hv with h | h
        · obtain ⟨i,hi,_⟩ := (left_bitRect ..).mp h
          exact hm v (List.mem_of_getElem? hi)
        · obtain ⟨i,hi,_⟩ := (right_bitRect ..).mp h
          exact hh v (List.mem_of_getElem? hi)
      exact hj.elim (step false) (step true)

  refine ⟨?_,?_,contiguous_broadcast all cbs⟩
  · intro v hv
    change v < top+r at hv
    rcases hit v hv with ha | ⟨l,hl,hm⟩
    · obtain ⟨l,hl⟩ := nonempty
      exact ⟨added l,inAdded l hl,(mem_broadcast ..).mpr (Or.inr ha)⟩
    · exact ⟨added l,inAdded l hl,(mem_broadcast ..).mpr (Or.inl hm)⟩
  · intro e he
    change e ∈ orderedEdges _ at he
    have h' := (mem_orderedEdges ..).mp he
    change e ∈ g.edges.toList ++ _ ++ _ ++ rectWrite atRect rects ++ _ ++ outerEdges atRect top r at h'
    simp only [List.mem_append] at h'
    rcases h' with (((((h' | h') | h') | h') | h') | h')
    · obtain ⟨l,hl,hu,hv⟩ := h.edge e h'
      exact ⟨added l,inAdded l (by simp only [bs,b₃,b₂,b₁,List.mem_append]; tauto),
        (mem_broadcast ..).mpr (Or.inl hu),(mem_broadcast ..).mpr (Or.inl hv)⟩
    · exact pathEdge g.n pad (fun l hl => by simp only [bs,b₃,b₂,b₁,List.mem_append]; tauto) e h'
    · exact pathEdge a p (fun l hl => by simp only [bs,b₃,b₂,b₁,List.mem_append]; tauto) e h'
    · obtain ⟨i,hi⟩ := (mem_rectWrite ..).mp h'
      have ht (j) (hj : j < 3) : atRect+3*i.val+j < top+r := by
        have := i.isLt
        dsimp [top,second,r]
        omega
      rcases (mem_rectEdges ..).mp hi with rfl | rfl | ⟨v,hv,rfl⟩ | ⟨v,hv,rfl⟩
      · exact oneGlobal _ _ (by simpa using ht 0 (by decide)) (hrr i 1 (by decide))
      · exact oneGlobal _ _ (ht 1 (by decide)) (hrr i 2 (by decide))
      · exact oneGlobal _ _ ((ends _ (List.get_mem ..) v (List.mem_append_left _ hv)).trans_le
          (by dsimp [top,second]; omega)) (by simpa using hrr i 0 (by decide))
      · rw [reverseEdge]
        exact oneGlobal _ _ ((ends _ (List.get_mem ..) v (List.mem_append_right _ hv)).trans_le
          (by dsimp [top,second]; omega)) (hrr i 2 (by decide))
    · exact pathEdge second p' (fun _ hl => List.mem_append_right _ hl) e h'
    · obtain ⟨i,hi,j,hj,_,rfl⟩ := (mem_outerEdges ..).mp h'
      exact oneGlobal j (top+i) (hj.trans_le (Nat.le_add_right ..))
        (List.mem_append_right _ ((mem_ids ..).mpr (by omega)))

#print axioms tail_covers

end WidthPaper.ReductionComplete


