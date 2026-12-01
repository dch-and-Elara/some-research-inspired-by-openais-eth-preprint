import ProtectedProduct

namespace CNFCompiler

open Finset Crown CrownCompose

variable {m : ℕ} {β : Type*} [Fintype β] [DecidableEq β]

abbrev bareHelper : Slots m ↪ Vert m β := Function.Embedding.inr

def bareBoundary : Boundary m β ↪ Vert m β :=
  (Equiv.sumComm (InnerOld m β) (Fin m)).toEmbedding.trans Function.Embedding.inl

private def bareInclusion : Vert m β ↪ OuterOld m β := Function.Embedding.inl

theorem compressedBare_distinct (E : Finset (InnerOld m β × InnerOld m β))
    (hE : DistinctEdges E) : DistinctEdges (compressedBare E) := by
  classical
  intro p hp he
  have hm := (mem_filter.mp hp).2
  exact compressedEdges_distinct hE _ hm (congrArg Sum.inl he)

private theorem compressedBare_truth (E : Finset (InnerOld m β × InnerOld m β))
    (U : Finset (Vert m β)) :
    truth (compressedBare E) U = truth (compressedEdges E) (U.map bareInclusion) := by
  classical
  have hiff : Satisfies (compressedBare E) U ↔
      Satisfies (compressedEdges E) (U.map bareInclusion) := by
    constructor
    · intro h ⟨x,y⟩ he
      rcases (mem_compressedEdges E _ _).mp he with ⟨a,b,_,rfl,rfl⟩ | ⟨a,b,_,rfl,rfl⟩
      · have he' : (bareBoundary (Sum.inl a),bareBoundary (Sum.inl b)) ∈ compressedBare E :=
          mem_filter.mpr ⟨mem_univ _,he⟩
        simpa [bareInclusion,Function.Embedding.inl_apply] using h _ he'
      · have he' : (a,b) ∈ compressedBare E := mem_filter.mpr ⟨mem_univ _,he⟩
        simpa [bareInclusion] using h _ he'
    · intro h ⟨x,y⟩ hp
      have he : (Sum.inl x,Sum.inl y) ∈ compressedEdges E := (mem_filter.mp hp).2
      simpa [bareInclusion] using h _ he
  exact congrArg (fun p => @bit p (Classical.propDecidable p)) (propext hiff)

/-- The compressed graph with the dummy removed projects to the actual dense first crown. -/
theorem compressedBare_projection (E : Finset (InnerOld m β × InnerOld m β))
    (U : Finset (Vert m β)) (hU : Disjoint (helpers (bareHelper : Slots m ↪ Vert m β)) U) :
    paritySum (truth (compressedBare E)) (helpers bareHelper) U =
      truth (edges innerHelper E) (pull bareBoundary U) := by
  classical
  have hmap : (helpers (bareHelper : Slots m ↪ Vert m β)).map bareInclusion =
      helpers (outerHelper : Slots m ↪ OuterOld m β) := by
    simp [helpers, map_map, bareInclusion, bareHelper, outerHelper]
  have hd : Disjoint (helpers (outerHelper : Slots m ↪ OuterOld m β)) (U.map bareInclusion) := by
    rw [← hmap]
    apply disjoint_left.mpr
    intro v hv hu
    obtain ⟨a,ha,rfl⟩ := mem_map.mp hv
    exact disjoint_left.mp hU ha (by simpa using hu)
  have hproj := actual_gadget_projection E (U.map bareInclusion) hd
  have hp : pull boundaryEmbedding (U.map bareInclusion) = pull bareBoundary U := by
    ext v
    simp only [mem_pull]
    change bareInclusion (bareBoundary v) ∈ U.map bareInclusion ↔ _
    simp
  rw [hp] at hproj
  rw [← hproj]
  simp only [helpers,parity_labeled]
  apply sum_congr rfl
  intro a _
  rw [compressedBare_truth, map_union, map_map]
  rfl

end CNFCompiler
