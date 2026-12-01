import ReductionBags

set_option autoImplicit false

namespace WidthPaper.ReductionComplete

open Emitter FinalTail

/-- Decomposition conditions stated on the actual numeric lists. -/
structure RawCovers (g : RawLayout) : Prop where
  vertex : ∀ v < g.n, ∃ b ∈ g.bags.toList, v ∈ b
  edge : ∀ e ∈ g.edges.toList, ∃ b ∈ g.bags.toList, e.1.1 ∈ b ∧ e.2.1 ∈ b
  interval : Contiguous g.bags.toList

theorem rawLayoutOf_covers (x : PathInstance) (h : x.ValidPath) :
    RawCovers (rawLayoutOf x) where
  vertex := by
    intro v hv
    let i : Fin x.n := ⟨v,hv⟩
    obtain ⟨t,ht⟩ := h.1 i
    exact ⟨(x.bags.get t).map Fin.val,List.mem_map.mpr ⟨_,List.get_mem ..,rfl⟩,
      List.mem_map.mpr ⟨i,ht,rfl⟩⟩
  edge := by
    intro e he
    change e ∈ x.clauses.map rawPair at he
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp he
    obtain ⟨t,hu,hv⟩ := h.2.1 p hp
    exact ⟨(x.bags.get t).map Fin.val,List.mem_map.mpr ⟨_,List.get_mem ..,rfl⟩,
      List.mem_map.mpr ⟨_,hu,rfl⟩, List.mem_map.mpr ⟨_,hv,rfl⟩⟩
  interval := contiguous_raw x h

private theorem decoded_bag {x : PathInstance} (b : List Nat)
    (hb : b ∈ x.bags.map (List.map Fin.val)) :
    ∃ i : Fin x.bags.length, (x.bags.get i).map Fin.val = b := by
  obtain ⟨bs,hbs,he⟩ := List.mem_map.mp hb
  obtain ⟨i,eq⟩ := List.mem_iff_get.mp hbs
  exact ⟨i,eq ▸ he⟩

private theorem mem_fin_bag {n : Nat} {v : Fin n} {b : List (Fin n)}
    (h : v.val ∈ b.map Fin.val) : v ∈ b := by
  obtain ⟨u,hu,he⟩ := List.mem_map.mp h
  exact (Fin.ext he) ▸ hu

theorem decoded_valid {g : RawLayout} {x : PathInstance} (hx : g.toInstance = some x)
    (c : RawCovers g) : x.ValidPath := by
  obtain ⟨hn,_,he,hb⟩ := layout_fields_of_decode hx
  constructor
  · intro v
    obtain ⟨b,hm,hv⟩ := c.vertex v.val (hn ▸ v.isLt)
    obtain ⟨i,hi⟩ := decoded_bag b (hb ▸ hm)
    exact ⟨i,mem_fin_bag (hi ▸ hv)⟩
  constructor
  · intro e hm
    obtain ⟨b,hb',hu,hv⟩ := c.edge (rawPair e) (he ▸ List.mem_map.mpr ⟨e,hm,rfl⟩)
    obtain ⟨i,hi⟩ := decoded_bag b (hb ▸ hb')
    exact ⟨i,mem_fin_bag (hi ▸ hu),mem_fin_bag (hi ▸ hv)⟩
  · exact contiguous_decoded (hb ▸ c.interval)

/-- Positivity and different endpoints, before finite decoding. -/
def PositiveEdges (es : List RawEdge) : Prop :=
  ∀ e ∈ es, (e.1.2 = true ∧ e.2.2 = true) ∧ e.1.1 ≠ e.2.1

theorem decoded_positive {g : RawLayout} {x : PathInstance} (hx : g.toInstance = some x)
    (h : PositiveEdges g.edges.toList) : x.Positive ∧ x.UnitFree := by
  obtain ⟨_,_,he,_⟩ := layout_fields_of_decode hx
  have hp (e : Literal x.n × Literal x.n) (hm : e ∈ x.clauses) :=
    h (rawPair e) (he ▸ List.mem_map.mpr ⟨e,hm,rfl⟩)
  exact ⟨fun _ hm => (hp _ hm).1,fun _ hm eq => (hp _ hm).2 (congrArg Fin.val eq)⟩

theorem raw_positive {x : PathInstance} (hp : x.Positive) (hu : x.UnitFree) :
    PositiveEdges (rawLayoutOf x).edges.toList := by
  intro e he
  change e ∈ x.clauses.map rawPair at he
  obtain ⟨p,hm,rfl⟩ := List.mem_map.mp he
  exact ⟨hp p hm,fun eq => hu p hm (Fin.ext eq)⟩

#print axioms decoded_valid
#print axioms decoded_positive

end WidthPaper.ReductionComplete

