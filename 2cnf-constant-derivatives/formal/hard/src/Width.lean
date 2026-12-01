import Mathlib.Data.Finset.Sum
import Mathlib.Data.Fintype.Card
import Lean.Elab.Tactic.Omega

namespace TwoCNFWidth

/-- A path decomposition indexed by an ordered sequence. The edge relation may
be presented in either orientation. Every vertex must occur. -/
structure Covers {V I : Type*} [LinearOrder I] (adj : V → V → Prop)
    (bags : I → Finset V) : Prop where
  vertex : ∀ v, ∃ i, v ∈ bags i
  edge : ∀ u v, adj u v → ∃ i, u ∈ bags i ∧ v ∈ bags i
  interval : ∀ u i j k, i ≤ j → j ≤ k → u ∈ bags i → u ∈ bags k → u ∈ bags j

variable {V I H : Type*} [LinearOrder I] [Nonempty I] [Fintype H]
variable {adj : V → V → Prop} {bags : I → Finset V}

def broadcastBags (bags : I → Finset V) (i : I) : Finset (V ⊕ H) :=
  (bags i).disjSum Finset.univ

/-- Any incident edges of the broadcast vertices are permitted. The induced
old-old edges must already be covered. -/
theorem broadcast_covers (hc : Covers adj bags)
    (target : (V ⊕ H) → (V ⊕ H) → Prop)
    (hold : ∀ u v, target (.inl u) (.inl v) → adj u v) :
    Covers target (broadcastBags (H:=H) bags) := by
  classical
  have left (i : I) (v : V) : Sum.inl v ∈ broadcastBags (H:=H) bags i ↔ v ∈ bags i := by
    simp [broadcastBags]
  have right (i : I) (h : H) : Sum.inr h ∈ broadcastBags (H:=H) bags i := by
    simp [broadcastBags]
  constructor
  · rintro (v|h)
    · obtain ⟨i,hi⟩ := hc.vertex v
      exact ⟨i,(left i v).mpr hi⟩
    · exact ⟨Classical.arbitrary I,right _ h⟩
  · rintro (u|a) (v|b) h
    · obtain ⟨i,hu,hv⟩ := hc.edge _ _ (hold u v h)
      exact ⟨i,(left i u).mpr hu,(left i v).mpr hv⟩
    · obtain ⟨i,hu⟩ := hc.vertex u
      exact ⟨i,(left i u).mpr hu,right i b⟩
    · obtain ⟨i,hv⟩ := hc.vertex v
      exact ⟨i,right i a,(left i v).mpr hv⟩
    · exact ⟨Classical.arbitrary I,right _ a,right _ b⟩
  · rintro (v|h) i j k hij hjk hi hk
    · exact (left j v).mpr (hc.interval v i j k hij hjk ((left i v).mp hi) ((left k v).mp hk))
    · exact right j h

omit [LinearOrder I] [Nonempty I] in
theorem broadcast_bag_card (i : I) :
    (broadcastBags (H:=H) bags i).card = (bags i).card + Fintype.card H := by
  simp [broadcastBags]

theorem two_crown_threshold {m n u b s : ℕ} (hu : n < u) :
    min (2*b + min (2*m+s) (u+2*m)) (u+2*m+1+2*b) ≤ 2*b+2*m+n ↔ s ≤ n := by
  omega

#print axioms broadcast_covers
#print axioms broadcast_bag_card
#print axioms two_crown_threshold
end TwoCNFWidth
