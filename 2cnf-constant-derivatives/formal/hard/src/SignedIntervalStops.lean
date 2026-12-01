import SignedDenseCompaction

set_option autoImplicit false

namespace WidthPaper.ReductionComplete.Normalize

open CopyParity.CNF CNFLayout SignedLift

/-- The anchor is deliberately retained until group close; the first
successor entry is not its stop. -/
theorem anchor_stop_exact {N L T : Nat} (W : Walk (Fin N) L T) (v : Fin N) :
    stop W v 0 = W.close v := by
  simp [stop]

/-- The successor rule applies precisely to the nonanchor interior slots. -/
theorem interior_stop_exact {N L T : Nat} (W : Walk (Fin N) L T) (v : Fin N)
    (j : Fin (L+1)) (nonanchor : j ≠ 0) (inside : j.val+1<L+1) :
    stop W v j = W.enter v ⟨j.val+1,inside⟩ := by
  unfold stop
  rw [dif_pos ⟨inside,nonanchor⟩]

theorem final_stop_exact {N L T : Nat} (W : Walk (Fin N) L T) (v : Fin N)
    (j : Fin (L+1)) (last : j.val+1=L+1) : stop W v j = W.close v := by
  unfold stop
  exact dif_neg (fun h => (Nat.ne_of_lt h.1) last)

/-- A dense emitter can recognize all group events from inclusive interval
endpoints, plus the real matching-edge clock. In particular it need not
physically store a separate list of group closing ticks. -/
theorem eventTimes_iff_inclusive_endpoints {N L T M : Nat} (W : Walk (Fin N) L T)
    (edge : Fin M → Fin T) (t : Fin T) :
    t ∈ eventTimes W edge ↔
      (∃ p : CycleCopy (Fin N) L, W.enter p.1 p.2=t ∨ stop W p.1 p.2=t) ∨
        (∃ i : Fin M, edge i=t) := by
  simp only [eventTimes,Finset.mem_union,Finset.mem_image,Finset.mem_univ,true_and]
  constructor
  · rintro ((⟨x,h⟩ | ⟨v,h⟩) | ⟨i,h⟩)
    · exact Or.inl ⟨x,Or.inl h⟩
    · exact Or.inl ⟨⟨v,0⟩,Or.inr ((anchor_stop_exact W v).trans h)⟩
    · exact Or.inr ⟨i,h⟩
  · rintro (⟨x,h | h⟩ | ⟨i,h⟩)
    · exact Or.inl (Or.inl ⟨x,h⟩)
    · unfold stop at h
      split at h
      · rename_i test
        exact Or.inl (Or.inl ⟨⟨x.1,⟨x.2.val+1,test.1⟩⟩,h⟩)
      · exact Or.inl (Or.inr ⟨x.1,h⟩)
    · exact Or.inr ⟨i,h⟩

#print axioms anchor_stop_exact
#print axioms interior_stop_exact
#print axioms final_stop_exact
#print axioms eventTimes_iff_inclusive_endpoints
end WidthPaper.ReductionComplete.Normalize
