import ReductionRawCover

set_option autoImplicit false

namespace WidthPaper.ReductionComplete

open Emitter FinalTail

theorem positiveEdge_shape {u v : Nat} (hne : u ≠ v) :
    ((positiveEdge u v).1.2 = true ∧ (positiveEdge u v).2.2 = true) ∧
      (positiveEdge u v).1.1 ≠ (positiveEdge u v).2.1 := by
  exact ⟨⟨rfl,rfl⟩,by dsimp [positiveEdge]; omega⟩

open private WidthPaper.Emitter.triangle WidthPaper.Emitter.cross WidthPaper.Emitter.pair
  WidthPaper.Emitter.site WidthPaper.Emitter.wireBlock WidthPaper.Emitter.clauseBlock from TriangleLayout in
theorem triangle_shape {w : Nat} (F : WireCNF w) (k : Nat) :
    (triangleInstance F k).Positive ∧ (triangleInstance F k).UnitFree := by
  have shape (e : Literal (3*(w+F.length)) × Literal (3*(w+F.length)))
      (he : e ∈ triangleClauses F) :
      (e.1.sign = true ∧ e.2.sign = true) ∧ e.1.index ≠ e.2.index := by
    rw [triangleClauses,List.mem_append] at he
    rcases he with h | h
    · obtain ⟨g,_,hm⟩ := List.mem_flatMap.mp h
      simp only [WidthPaper.Emitter.triangle,List.mem_cons,List.not_mem_nil,or_false] at hm
      rcases hm with rfl | rfl | rfl <;> refine ⟨⟨rfl,rfl⟩,fun he => ?_⟩ <;>
        have hv := congrArg Fin.val he <;>
        simp [WidthPaper.Emitter.pair,WidthPaper.Emitter.site] at hv
    · obtain ⟨j,_,hm⟩ := List.mem_flatMap.mp h
      obtain ⟨l,_,rfl⟩ := List.mem_map.mp hm
      refine ⟨⟨rfl,rfl⟩,fun he => ?_⟩
      have hv := congrArg Fin.val he
      have hlt := l.index.isLt
      change 3*l.index.val+(if l.sign then (1 : Fin 3) else 0).val = 3*(w+j.val)+0 at hv
      cases l.sign <;> simp at hv <;> omega
  exact ⟨fun e h => (shape e h).1,fun e h => (shape e h).2⟩

theorem tail_positive (g : RawLayout) (inputs n : Nat) (z : Bool)
    (h : PositiveEdges g.edges.toList) (hin : 3*inputs ≤ g.n) :
    PositiveEdges (tailFields g inputs n z).edges.toList := by
  unfold tailFields
  dsimp only
  let pad := padding g inputs
  let a := g.n+pad
  let hs := helperIds a inputs
  let p := payloadSize z n
  let marks := ids (a+p) hs.length
  let start := a+p+hs.length
  let rects := (marks, publicIds inputs ++ ids a p) ::
      bitRects marks hs (List.range (Nat.clog 2 hs.length))
  let r := 3*rects.length
  let second := start+r
  let p' := payloadSize z (2*hs.length+n)
  let top := second+p'
  have pathShape (a n : Nat) :
      PositiveEdges ((pathPairs a n).map fun (u,v) => positiveEdge u v) := by
    intro e he
    obtain ⟨⟨u,v⟩,hp,rfl⟩ := List.mem_map.mp he
    have h := (pathPairs_iff ..).mp hp
    exact positiveEdge_shape (by omega)
  have mark_below (v : Nat) (h : v ∈ marks) : v < start := ((mem_ids ..).mp h).2
  have helper_below (v : Nat) (h : v ∈ hs) : v < start := by
    have hl : v < a := List.mem_range.mp (List.mem_filter.mp h).1
    dsimp [start]
    omega
  have rectEnd (q : List Nat × List Nat) (hq : q ∈ rects) :
      ∀ v ∈ q.1 ++ q.2, v < start := by
    intro v hv
    rcases List.mem_cons.mp hq with e | hq
    · subst q
      simp only [List.mem_append] at hv
      rcases hv with h | h | h
      · exact mark_below v h
      · exact (publicIds_mem h).trans_le (by dsimp [start,a,pad]; omega)
      · exact (((mem_ids ..).mp h).2).trans_le (Nat.le_add_right ..)
    · obtain ⟨bit,_,hm⟩ := List.mem_flatMap.mp hq
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
      have step (b : Bool) (e : q = bitRect marks hs bit b) : v < start := by
        subst q
        rcases List.mem_append.mp hv with h | h
        · obtain ⟨i,hi,_⟩ := (left_bitRect ..).mp h
          exact mark_below v (List.mem_of_getElem? hi)
        · obtain ⟨i,hi,_⟩ := (right_bitRect ..).mp h
          exact helper_below v (List.mem_of_getElem? hi)
      exact hm.elim (step false) (step true)
  intro e he
  change e ∈ orderedEdges _ at he
  have hm := (mem_orderedEdges ..).mp he
  change e ∈ g.edges.toList ++ _ ++ _ ++ rectWrite start rects ++ _ ++ outerEdges start top r at hm
  simp only [List.mem_append] at hm
  rcases hm with (((((hm | hm) | hm) | hm) | hm) | hm)
  · exact h e hm
  · exact pathShape g.n pad e hm
  · exact pathShape a p e hm
  · obtain ⟨i,hi⟩ := (mem_rectWrite ..).mp hm
    have bd := rectEnd _ (List.get_mem rects i)
    rcases (mem_rectEdges ..).mp hi with rfl | rfl | ⟨v,hv,rfl⟩ | ⟨v,hv,rfl⟩
    · exact positiveEdge_shape (by omega)
    · exact positiveEdge_shape (by omega)
    · have hh := bd v (List.mem_append_left _ hv)
      exact positiveEdge_shape (by omega)
    · have hh := bd v (List.mem_append_right _ hv)
      exact positiveEdge_shape (by omega)
  · exact pathShape second p' e hm
  · obtain ⟨i,_,v,hv,_,rfl⟩ := (mem_outerEdges ..).mp hm
    exact positiveEdge_shape (by omega)

#print axioms triangle_shape
#print axioms tail_positive

end WidthPaper.ReductionComplete


