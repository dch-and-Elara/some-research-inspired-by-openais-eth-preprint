import Width
import Cover

namespace TwoCNFWidth
open CrownGadget
variable {V J I : Type*} [Fintype J] [LinearOrder I] [Nonempty I]

/-- The original variables (including the fresh isolated dummy), private bits
of the rectangles, and the matching second crown markers are distinct types. -/
abbrev FinalVertex (V J : Type*) := V ⊕ ((J × Fin 3) ⊕ (J × Fin 3))

def originalOrPrivate : CrownGadget.Vertex V J → FinalVertex V J :=
  Sum.elim Sum.inl (Sum.inr ∘ Sum.inl)

/-- The actual edge list after retaining old clauses, inserting a family
of rectangle gadgets and adding the second crown (every old bit but its mate). -/
inductive FinalEdge (base : V → V → Prop) (r : J → Rectangle V) :
    FinalVertex V J → FinalVertex V J → Prop
  | original {u v} (h : base u v) : FinalEdge base r (.inl u) (.inl v)
  | inside {u v} (h : GadgetEdge r u v) : FinalEdge base r (originalOrPrivate u) (originalOrPrivate v)
  | guardOld (j : J × Fin 3) (v : V) : FinalEdge base r (.inr (.inr j)) (.inl v)
  | guardPrivate {j k : J × Fin 3} (different : j ≠ k) :
      FinalEdge base r (.inr (.inr j)) (.inr (.inl k))

omit [Fintype J] in
theorem final_old_edges (base : V → V → Prop) (r : J → Rectangle V) {u v : V} :
    FinalEdge base r (.inl u) (.inl v) ↔ base u v := by
  constructor
  · intro h
    generalize hu : (Sum.inl u : FinalVertex V J) = x at h
    generalize hv : (Sum.inl v : FinalVertex V J) = y at h
    cases h with
    | original h => simp_all
    | inside h =>
      cases h <;> simp [originalOrPrivate, Function.comp_def] at *
    | guardOld => simp at hu
    | guardPrivate => simp at hu
  · exact FinalEdge.original

theorem final_path {base : V → V → Prop} {bags : I → Finset V} (r : J → Rectangle V)
    (cover : Covers base bags) :
    Covers (FinalEdge base r) (broadcastBags bags) :=
  broadcast_covers cover _ fun _ _ => (final_old_edges base r).mp

omit [LinearOrder I] [Nonempty I] in
theorem final_bag_card (bags : I → Finset V) (i : I) (m : ℕ) :
    (broadcastBags (H := (CrownRectangle m × Fin 3) ⊕ (CrownRectangle m × Fin 3)) bags i).card =
      (bags i).card + 2*(3*(2*Nat.clog 2 m+1)) := by
  simp only [broadcast_bag_card, Fintype.card_sum, crown_helper_count, two_mul]

#print axioms final_path
#print axioms final_bag_card
#print axioms final_old_edges
end TwoCNFWidth
