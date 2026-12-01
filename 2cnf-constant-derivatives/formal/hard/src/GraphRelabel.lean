import ZeroCrownEndpoint
import AddressEndpoint

namespace CNFTrace

open Crown CrownCompose CNFCompiler Finset

variable {V W : Type} [DecidableEq V] [DecidableEq W]

def relabelEdges (e : V ↪ W) (E : Finset (V × V)) :
    Finset (W × W) := E.map (e.prodMap e)

omit [DecidableEq V] [DecidableEq W] in
theorem relabel_distinct (e : V ↪ W) (E : Finset (V × V)) (h : DistinctEdges E) :
    DistinctEdges (relabelEdges e E) := by
  intro p hp hp'
  obtain ⟨⟨x,y⟩,he,rfl⟩ := mem_map.mp hp
  exact h (x,y) he (e.injective hp')

omit [DecidableEq V] [DecidableEq W] in
theorem relabel_truth (e : V ↪ W) (E : Finset (V × V)) (U : Finset W) :
    truth (relabelEdges e E) U = truth E (pull e U) := by
  classical
  have hs : Satisfies (relabelEdges e E) U ↔ Satisfies E (pull e U) := by
    constructor
    · intro h p hp
      simpa only [mem_pull] using h (e p.1,e p.2) (mem_map_of_mem _ hp)
    · intro h p hp
      obtain ⟨⟨x,y⟩,hh,rfl⟩ := mem_map.mp hp
      simpa only [mem_pull] using h (x,y) hh
  exact congrArg (fun P => @bit P (Classical.propDecidable P)) (propext hs)

theorem parity_relabel (e : V ↪ W) (f : Finset V → Bit) (S : Finset V) (U : Finset W) :
    paritySum (fun U => f (pull e U)) (S.map e) U = paritySum f S (pull e U) := by
  classical
  unfold paritySum
  refine sum_bij (fun A _ => pull e A) ?_ ?_ ?_ ?_
  · intro A hA
    refine mem_powerset.mpr fun v hv => ?_
    have hm := mem_powerset.mp hA ((mem_pull e A v).mp hv)
    simpa using hm
  · intro A hA B hB he
    have hA' : (pull e A).map e = A := by
      ext w
      constructor
      · rintro hw
        obtain ⟨v,hv,rfl⟩ := mem_map.mp hw
        exact (mem_pull _ _ _).mp hv
      · intro hw
        obtain ⟨v,_,rfl⟩ := mem_map.mp (mem_powerset.mp hA hw)
        exact mem_map_of_mem _ ((mem_pull _ _ _).mpr hw)
    have hB' : (pull e B).map e = B := by
      ext w
      constructor
      · intro hw
        obtain ⟨v,hv,rfl⟩ := mem_map.mp hw
        exact (mem_pull _ _ _).mp hv
      · intro hw
        obtain ⟨v,_,rfl⟩ := mem_map.mp (mem_powerset.mp hB hw)
        exact mem_map_of_mem _ ((mem_pull _ _ _).mpr hw)
    exact hA'.symm.trans ((congrArg (Finset.map e) he).trans hB')
  · intro A hA
    exact ⟨A.map e,mem_powerset.mpr (map_subset_map.mpr (mem_powerset.mp hA)),pull_map _ _⟩
  · intro A _
    apply congrArg f
    ext v
    simp

theorem relabel_parity (e : V ↪ W) (E : Finset (V × V)) (S : Finset V) (U : Finset W) :
    paritySum (truth (relabelEdges e E)) (S.map e) U = paritySum (truth E) S (pull e U) := by
  rw [funext (relabel_truth e E),parity_relabel]

theorem bcd_relabel (e : V ≃ W) (E : Finset (V × V)) (c : Bit) (k : Nat) :
    BoundedDerivative (truth (relabelEdges e.toEmbedding E)) c k ↔
      BoundedDerivative (truth E) c k := by
  classical
  have hmap (A : Finset W) : (pull e.toEmbedding A).map e.toEmbedding = A := by
    ext w
    obtain ⟨v,rfl⟩ := e.surjective w
    simp
  have hd (A : Finset V) (B : Finset W) :
      Disjoint (A.map e.toEmbedding) B ↔ Disjoint A (pull e.toEmbedding B) := by
    rw [disjoint_left,disjoint_left]
    exact ⟨fun h x hx hb => h (mem_map_of_mem _ hx) (mem_pull _ _ _ |>.mp hb),
      fun h w hw hb => by
        obtain ⟨v,hv,rfl⟩ := mem_map.mp hw
        exact h hv ((mem_pull _ _ _).mpr hb)⟩
  constructor
  · rintro ⟨S,hn,hs,hk⟩
    let A := pull e.toEmbedding S
    have hA : A.map e.toEmbedding = S := hmap S
    have hcard : A.card = S.card := by simpa only [card_map] using congrArg card hA
    refine ⟨A,card_pos.mp (hcard ▸ card_pos.mpr hn),fun U hU => ?_,by omega⟩
    have h' : Disjoint S (U.map e.toEmbedding) := by rw [← hA,hd,pull_map]; exact hU
    have hp := hs (U.map e.toEmbedding) h'
    rw [← hA,relabel_parity,pull_map] at hp
    exact hp
  · rintro ⟨S,hn,hs,hk⟩
    exact ⟨S.map e.toEmbedding,hn.map,fun U hU => by
      rw [relabel_parity]
      exact hs _ ((hd S U).mp hU),by simpa⟩

theorem two_point_full : anfOf (truth (pathEdges 2)) univ = 1 := by
  simpa [allowed,b,TwoCNFWidth.PathPayload.pathParity] using
    actual_path_anf ([false,false] : List Bool)

theorem fixed_one (k : Nat) : BoundedDerivative (truth (pathEdges 2)) 1 k ↔ 2 ≤ k := by
  rw [bounded_bcd_iff_maximal]
  constructor
  · rintro ⟨A,_,hA,hk⟩
    have ha := hA.2 univ (subset_univ _) (by rw [two_point_full]; exact one_ne_zero)
    simp [← ha] at hk
    exact hk
  · intro hk
    exact ⟨univ, by simp,⟨by rw [two_point_full]; exact one_ne_zero,
      fun A hA _ => Subset.antisymm (subset_univ _) hA⟩, by simpa⟩

theorem fixed_zero_no : ¬ BoundedDerivative (truth (pathEdges 4)) 0 1 := by
  rintro ⟨A,_,ha,hs⟩
  have h : NoCover (anfOf (truth (pathEdges 4))) A := by
    apply (constant_zero_iff_noCover _ _).mp
    simpa only [eval_anfOf] using ha
  have := actual_path_budget 1 A h
  omega

theorem fixed_zero_yes : BoundedDerivative (truth (pathEdges 4)) 0 4 := by
  refine ⟨univ,by simp,?_ ,by simp⟩
  have h : NoCover (anfOf (truth (pathEdges 4))) univ := by
    intro A hA
    have h' : A = univ := Subset.antisymm (subset_univ _) hA
    simpa [h'] using actual_path_full 1
  simpa only [eval_anfOf] using (constant_zero_iff_noCover _ _).mpr h

end CNFTrace
