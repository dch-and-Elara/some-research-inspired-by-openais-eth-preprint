import ReductionChecks

set_option autoImplicit false

namespace WidthPaper.ReductionComplete

open Emitter FinalTail

/-- A bag list has the interval property on the actual list indices. -/
def Contiguous (bs : List (List Nat)) : Prop :=
  ∀ (v i j k : Nat) (hi : i < bs.length) (hj : j < bs.length) (hk : k < bs.length),
    i ≤ j → j ≤ k → v ∈ bs[i] → v ∈ bs[k] → v ∈ bs[j]

theorem contiguous_append {xs ys : List (List Nat)}
    (hx : Contiguous xs) (hy : Contiguous ys)
    (disjoint : ∀ a ∈ xs, ∀ b ∈ ys, ∀ v ∈ a, v ∉ b) : Contiguous (xs ++ ys) := by
  intro v i j k hi hj hk hij hjk hvi hvk
  by_cases hK : k < xs.length
  · have hJ : j < xs.length := by omega
    have hI : i < xs.length := by omega
    simp only [List.getElem_append_left hI,List.getElem_append_left hJ,List.getElem_append_left hK] at *
    exact hx v i j k hI hJ hK hij hjk hvi hvk
  · have hK' : xs.length ≤ k := by omega
    rw [List.getElem_append_right hK'] at hvk
    by_cases hI : i < xs.length
    · rw [List.getElem_append_left hI] at hvi
      exact (disjoint _ (List.getElem_mem hI) _ (List.getElem_mem (by simp at hk; omega)) _ hvi hvk).elim
    · have hI' : xs.length ≤ i := by omega
      have hJ' : xs.length ≤ j := by omega
      rw [List.getElem_append_right hI'] at hvi
      rw [List.getElem_append_right hJ']
      exact hy v (i-xs.length) (j-xs.length) (k-xs.length) _ _ _
        (Nat.sub_le_sub_right hij _) (Nat.sub_le_sub_right hjk _) hvi hvk

theorem contiguous_broadcast (global : List Nat) {bs : List (List Nat)}
    (h : Contiguous bs) : Contiguous (broadcast global bs) := by
  intro v i j k hi hj hk hij hjk hvi hvk
  simp only [broadcast,List.getElem_map,mem_broadcast] at hvi hvk ⊢
  rcases hvi with hvi | hvi
  · rcases hvk with hvk | hvk
    · exact Or.inl (h v i j k (by simpa [broadcast] using hi)
        (by simpa [broadcast] using hj) (by simpa [broadcast] using hk) hij hjk hvi hvk)
    · exact Or.inr hvk
  · exact Or.inr hvi

theorem contiguous_raw (x : PathInstance) (h : x.ValidPath) :
    Contiguous (x.bags.map (List.map Fin.val)) := by
  intro v i j k hi hj hk hij hjk hvi hvk
  simp only [List.length_map] at hi hj hk
  simp only [List.getElem_map,List.mem_map] at hvi hvk ⊢
  obtain ⟨w,hw,rfl⟩ := hvi
  obtain ⟨u,hu,he⟩ := hvk
  have e : u = w := Fin.ext he
  subst u
  exact ⟨w,h.2.2 w ⟨i,hi⟩ ⟨j,hj⟩ ⟨k,hk⟩ hij hjk hw hu,rfl⟩

theorem contiguous_decoded {x : PathInstance}
    (h : Contiguous (x.bags.map (List.map Fin.val))) :
    ∀ (v : Fin x.n) (i j k : Fin x.bags.length),
      i ≤ j → j ≤ k → v ∈ x.bags.get i → v ∈ x.bags.get k → v ∈ x.bags.get j := by
  intro v i j k hij hjk hvi hvk
  have hi : i.val < (x.bags.map (List.map Fin.val)).length := by simp
  have hj : j.val < (x.bags.map (List.map Fin.val)).length := by simp
  have hk : k.val < (x.bags.map (List.map Fin.val)).length := by simp
  have hraw (a : Fin x.bags.length) (hv : v ∈ x.bags.get a) :
      v.val ∈ (x.bags.map (List.map Fin.val))[a.val]'(by simp) := by
    rw [List.getElem_map]
    exact List.mem_map.mpr ⟨v,hv,rfl⟩
  have hm := h v.val i.val j.val k.val hi hj hk hij hjk (hraw i hvi) (hraw k hvk)
  simp only [List.getElem_map,List.mem_map] at hm
  obtain ⟨w,hw,he⟩ := hm
  exact (Fin.ext he) ▸ hw

theorem pathPairs_iff (a n u v : Nat) :
    (u,v) ∈ pathPairs a n ↔ a ≤ u ∧ u+1 = v ∧ v < a+n := by
  unfold pathPairs
  constructor
  · intro h
    obtain ⟨j,hj,eq⟩ := List.mem_iff_getElem.mp h
    have htail : j < (ids a n).tail.length := by
      rw [List.length_zip,Nat.lt_min] at hj
      exact hj.2
    have hn : j+1 < n := by rw [List.length_tail,ids_length] at htail; omega
    have eq' : (a+j,a+(j+1)) = (u,v) := by
      simpa [List.getElem_zip,List.getElem_tail,ids] using eq
    have h₁ := congrArg Prod.fst eq'
    have h₂ := congrArg Prod.snd eq'
    dsimp only at h₁ h₂
    omega
  · rintro ⟨hu,he,hv⟩
    let j := u-a
    have hj : j < ((ids a n).zip (ids a n).tail).length := by
      simp only [List.length_zip,List.length_tail,ids_length,j]
      omega
    apply List.mem_iff_getElem.mpr
    refine ⟨j,hj,?_⟩
    simp only [List.getElem_zip,List.getElem_tail,ids,List.getElem_map,List.getElem_range,Prod.mk.injEq]
    dsimp [j]
    omega

private theorem pathBags_positive (a n : Nat) :
    pathBags a (n+1) = [a] :: (pathPairs a (n+1)).map (fun (u,v) => [u,v]) := by
  simp [pathBags,ids,List.range_succ_eq_map]

/-- In the actual path writer, index t contains its new vertex and,
except at the initial event, the previous vertex. -/
theorem pathBag_at (a n t v : Nat) (ht : t < (pathBags a n).length) :
    v ∈ (pathBags a n)[t] ↔ a ≤ v ∧ v ≤ a+t ∧ a+t ≤ v+1 := by
  cases n with
  | zero => simp [pathBags,pathPairs,ids] at ht
  | succ n =>
    have hb := pathBags_positive a n
    have hh : t < n+1 := by rwa [pathBags_count] at ht
    cases t with
    | zero =>
      have he : (pathBags a (n+1))[0] = [a] := by
        exact List.getElem_of_eq hb _
      simp only [he,List.mem_singleton]
      omega
    | succ t =>
      have he : (pathBags a (n+1))[t+1] = [a+t,a+(t+1)] := by
        rw [List.getElem_of_eq hb]
        simp [pathPairs,List.getElem_zip,List.getElem_tail,ids]
      simp only [he,List.mem_cons,List.not_mem_nil,or_false]
      omega

theorem pathBags_contiguous (a n : Nat) : Contiguous (pathBags a n) := by
  intro v i j k hi hj hk hij hjk hvi hvk
  rw [pathBag_at] at hvi hvk ⊢
  omega

theorem pathBags_vertex {a n v : Nat} (ha : a ≤ v) (hv : v < a+n) :
    ∃ bag ∈ pathBags a n, v ∈ bag := by
  have ht : v-a < (pathBags a n).length := by rw [pathBags_count]; omega
  exact ⟨(pathBags a n)[v-a],List.getElem_mem ht,(pathBag_at ..).mpr (by omega)⟩

theorem pathBags_edge {a n u v : Nat} (h : (u,v) ∈ pathPairs a n) :
    ∃ bag ∈ pathBags a n, u ∈ bag ∧ v ∈ bag := by
  refine ⟨[u,v],List.mem_append_right _ (List.mem_map.mpr ⟨(u,v),h,rfl⟩),by simp⟩

#print axioms contiguous_append
#print axioms contiguous_broadcast
#print axioms pathPairs_iff
#print axioms pathBag_at
#print axioms pathBags_contiguous

end WidthPaper.ReductionComplete

