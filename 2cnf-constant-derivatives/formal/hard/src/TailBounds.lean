import TailEdges
import TailDecode

namespace WidthPaper.FinalTail

open Emitter Finset

private theorem pathEndpoints {a n : Nat} {u v : Nat} (h : (u,v) ∈ pathPairs a n) :
    u ∈ ids a n ∧ v ∈ ids a n := by
  obtain ⟨hu,hv⟩ := List.of_mem_zip h
  exact ⟨hu,List.mem_of_mem_tail hv⟩

theorem pathBag_members {a n : Nat} {b : List Nat} (h : b ∈ pathBags a n) :
    b.length ≤ 2 ∧ ∀ v ∈ b, v ∈ ids a n := by
  unfold pathBags at h
  obtain h | h := List.mem_append.mp h
  · obtain ⟨v,hv,rfl⟩ := List.mem_map.mp h
    have hv' : (ids a n).head? = some v := by
      cases he : (ids a n).head? <;> simp_all
    obtain ⟨vs,hh⟩ := List.head?_eq_some_iff.mp hv'
    exact ⟨by change 1 ≤ 2; decide,by simp [hh]⟩
  · obtain ⟨⟨u,v⟩,hp,rfl⟩ := List.mem_map.mp h
    obtain ⟨hu,hv⟩ := pathEndpoints hp
    refine ⟨by change 2 ≤ 2; decide,?_⟩
    intro j hj
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
    rcases hj with rfl | rfl
    · exact hu
    · exact hv

theorem raw_of_instance_bounded (x : PathInstance) :
    bounded (⟨x.n,(x.clauses.map rawPair).toArray,
      (x.bags.map (List.map Fin.val)).toArray,x.budget⟩ : RawLayout) := by
  constructor
  · intro e he
    change e ∈ x.clauses.map rawPair at he
    obtain ⟨⟨a,b⟩,_,rfl⟩ := List.mem_map.mp he
    exact ⟨a.index.isLt,b.index.isLt⟩
  · intro b hb v hv
    change b ∈ x.bags.map (List.map Fin.val) at hb
    obtain ⟨bs,_,rfl⟩ := List.mem_map.mp hb
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hv
    exact i.isLt

theorem publicIds_mem {u inputs : Nat} (hu : u ∈ publicIds inputs) : u < 3*inputs := by
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hu
  have := List.mem_range.mp hj
  omega

private theorem helperIds_mem {u padded inputs : Nat} (hu : u ∈ helperIds padded inputs) :
    u < padded :=
  List.mem_range.mp (List.mem_filter.mp hu).1

theorem helperIds_length {padded inputs : Nat} (h : 3*inputs ≤ padded) :
    (helperIds padded inputs).length = padded-inputs := by
  classical
  have hr : (publicIds inputs).toFinset ⊆ (List.range padded).toFinset := by
    intro u hu
    exact List.mem_toFinset.mpr (List.mem_range.mpr ((publicIds_mem (List.mem_toFinset.mp hu)).trans_le h))
  have hp : (publicIds inputs).Nodup :=
    (List.nodup_range).map (show Function.Injective (3*· : Nat → Nat) by
      intro a b he
      change 3*a = 3*b at he
      omega)
  have he : (helperIds padded inputs).toFinset =
      (List.range padded).toFinset \ (publicIds inputs).toFinset := by
    ext u
    simp [helperIds,Finset.mem_sdiff]
  have hnod : (helperIds padded inputs).Nodup := List.nodup_range.filter _
  rw [← List.toFinset_card_of_nodup hnod,
    he,Finset.card_sdiff_of_subset hr,List.toFinset_card_of_nodup List.nodup_range,
    List.toFinset_card_of_nodup hp,List.length_range]
  simp [publicIds]

def edgeBelow (B : Nat) (e : RawEdge) : Prop := e.1.1 < B ∧ e.2.1 < B

private theorem pairBelow {B u v : Nat} (hu : u < B) (hv : v < B) :
    edgeBelow B (positiveEdge u v) := by
  unfold edgeBelow positiveEdge
  dsimp only
  omega

private theorem pathBelow {a n B : Nat} (h : a+n ≤ B) (e : RawEdge)
    (he : e ∈ (pathPairs a n).map fun (x,y) => positiveEdge x y) : edgeBelow B e := by
  obtain ⟨⟨u,v⟩,hp,rfl⟩ := List.mem_map.mp he
  obtain ⟨hu,hv⟩ := pathEndpoints hp
  exact pairBelow (((mem_ids ..).mp hu).2.trans_le h) (((mem_ids ..).mp hv).2.trans_le h)

private theorem rectBelow {a B : Nat} {ps : List (List Nat × List Nat)}
    (h : a+3*ps.length ≤ B)
    (old : ∀ p ∈ ps, ∀ v ∈ p.1 ++ p.2, v < a) (e : RawEdge) (he : e ∈ rectWrite a ps) :
    edgeBelow B e := by
  obtain ⟨i,hi⟩ := (mem_rectWrite ..).mp he
  have hlt := i.isLt
  have hh (v : Nat) (hv : v ∈ (ps.get i).1 ++ (ps.get i).2) : v < B :=
    (old _ (List.get_mem ..) _ hv).trans_le (by omega)
  rcases (mem_rectEdges ..).mp hi with rfl | rfl | ⟨v,hv,rfl⟩ | ⟨v,hv,rfl⟩
  · exact pairBelow (by omega) (by omega)
  · exact pairBelow (by omega) (by omega)
  · exact pairBelow (hh v (List.mem_append_left _ hv)) (by omega)
  · exact pairBelow (by omega) (hh v (List.mem_append_right _ hv))

private theorem bitRect_old {A : Nat} (l r ts : List Nat)
    (hl : ∀ v ∈ l, v < A) (hr : ∀ v ∈ r, v < A) :
    ∀ p ∈ bitRects l r ts, ∀ v ∈ p.1 ++ p.2, v < A := by
  intro p hp v hv
  obtain ⟨j,_,hj⟩ := List.mem_flatMap.mp hp
  have test (b : Bool) (h : p = bitRect l r j b) : v < A := by
    subst p
    rcases List.mem_append.mp hv with hh | hh
    · obtain ⟨i,hi,_⟩ := (left_bitRect ..).mp hh
      exact hl _ (List.mem_of_getElem? hi)
    · obtain ⟨i,hi,_⟩ := (right_bitRect ..).mp hh
      exact hr _ (List.mem_of_getElem? hi)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
  exact hj.elim (test false) (test true)

theorem tail_bounded (g : RawLayout) (inputs n : Nat) (z : Bool) (hg : bounded g)
    (hi : 3*inputs ≤ g.n) : bounded (tailFields g inputs n z) := by
  unfold tailFields
  dsimp only
  generalize hPad : padding g inputs = d
  generalize hP : payloadSize z n = p
  generalize hHelpers : helperIds (g.n+d) inputs = hs
  generalize hMarks : ids (g.n+d+p) hs.length = ms
  generalize hP' : payloadSize z (2*hs.length+n) = p'
  let a := g.n+d+p+hs.length
  let rects := (ms,publicIds inputs ++ ids (g.n+d) p) ::
    bitRects ms hs (List.range (Nat.clog 2 hs.length))
  let r := 3*rects.length
  let t := a+r+p'
  have hm (v) (h : v ∈ ms) : v < a := by
    rw [← hMarks] at h
    exact ((mem_ids ..).mp h).2
  have hh (v) (h : v ∈ hs) : v < a := by
    rw [← hHelpers] at h
    exact (helperIds_mem h).trans_le (by dsimp [a]; omega)
  have hord : ∀ p ∈ rects, ∀ v ∈ p.1 ++ p.2, v < a := by
    intro pair h v hv
    rcases List.mem_cons.mp h with he | he
    · subst pair
      rcases List.mem_append.mp hv with vh | vh
      · exact hm _ vh
      · rcases List.mem_append.mp vh with h | h
        · exact (publicIds_mem h).trans_le (by dsimp [a]; omega)
        · exact (((mem_ids ..).mp h).2).trans_le (by dsimp [a]; omega)
    · exact bitRect_old _ _ _ hm hh _ he _ hv
  constructor
  · intro e he
    change e ∈ orderedEdges _ at he
    have h := (mem_orderedEdges ..).mp he
    change e ∈ g.edges.toList ++ _ ++ _ ++ rectWrite a rects ++ _ ++ outerEdges a t r at h
    change edgeBelow (t+r) e
    simp only [List.mem_append] at h
    rcases h with (((((h | h) | h) | h) | h) | h)
    · have hz := hg.1 _ h
      dsimp [a,t,r] at *
      exact ⟨by omega,by omega⟩
    · exact pathBelow (by dsimp [t,a]; omega) _ h
    · exact pathBelow (by dsimp [t,a]; omega) _ h
    · exact rectBelow (by dsimp [t,r]; omega) hord _ h
    · change e ∈ (pathPairs (a+r) p').map (fun (u,v) => positiveEdge u v) at h
      exact pathBelow (a := a+r) (n := p') (B := t+r) (by unfold t; omega) _ h
    · obtain ⟨i,hi,j,hj,_,rfl⟩ := (mem_outerEdges ..).mp h
      exact pairBelow (by omega) (by omega)
  · intro b hb v hv
    change b ∈ broadcast (ids a r ++ ids t r) _ at hb
    obtain ⟨b',hb',rfl⟩ := List.mem_map.mp hb
    change v < t+r
    rcases (mem_broadcast ..).mp hv with h | h
    · change b' ∈ g.bags.toList ++ pathBags g.n d ++ pathBags (g.n+d) p ++
         ms.map (fun v => [v]) ++ pathBags (a+r) p' at hb'
      simp only [List.mem_append] at hb'
      rcases hb' with ((((hx | hx) | hx) | hx) | hx)
      · have := hg.2 _ hx _ h
        dsimp [t,a]
        omega
      · have := ((mem_ids ..).mp ((pathBag_members hx).2 v h)).2
        dsimp [t,a]
        omega
      · have := ((mem_ids ..).mp ((pathBag_members hx).2 v h)).2
        dsimp [t,a]
        omega
      · obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hx
        have he : v = u := List.mem_singleton.mp h
        have := hm u hu
        dsimp [t]
        omega
      · have := ((mem_ids ..).mp ((pathBag_members hx).2 v h)).2
        dsimp [t]
        omega
    · rcases List.mem_append.mp h with h | h
      · have := ((mem_ids ..).mp h).2
        dsimp [t]
        omega
      · exact ((mem_ids ..).mp h).2

#print axioms helperIds_length
#print axioms tail_bounded

end WidthPaper.FinalTail
