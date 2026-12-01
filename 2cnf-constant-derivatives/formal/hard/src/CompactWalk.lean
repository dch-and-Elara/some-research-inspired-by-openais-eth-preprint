import TimedWalk
import Mathlib.Data.Finset.Sort

set_option autoImplicit false
set_option quotPrecheck false
set_option linter.unusedSectionVars false

open CopyParity.CNF CNFLayout

namespace WidthPaper.SignedLift

variable {V : Type} [Fintype V] {L T M : Nat}

def eventTimes (W : Walk V L T) (edge : Fin M → Fin T) : Finset (Fin T) :=
  (Finset.univ.image (fun x : CycleCopy V L => W.enter x.1 x.2) ∪
    Finset.univ.image W.close) ∪ Finset.univ.image edge

theorem event_bound (W : Walk V L T) (edge : Fin M → Fin T) :
    (eventTimes W edge).card ≤ Fintype.card V*(L+1)+Fintype.card V+M := by
  unfold eventTimes
  have e := Finset.card_union_le
    (Finset.univ.image (fun x : CycleCopy V L => W.enter x.1 x.2) ∪ Finset.univ.image W.close)
    (Finset.univ.image edge)
  have r := Finset.card_union_le
    (Finset.univ.image (fun x : CycleCopy V L => W.enter x.1 x.2)) (Finset.univ.image W.close)
  have a := Finset.card_image_le (s := (Finset.univ : Finset (CycleCopy V L)))
    (f := fun x => W.enter x.1 x.2)
  have b := Finset.card_image_le (s := (Finset.univ : Finset V)) (f := W.close)
  have c := Finset.card_image_le (s := (Finset.univ : Finset (Fin M))) (f := edge)
  rw [Finset.card_univ,cycleCopy_card] at a
  rw [Finset.card_univ] at b
  rw [Finset.card_univ,Fintype.card_fin] at c
  omega

variable (W : Walk V L T) (edge : Fin M → Fin T)
local notation "S" => (eventTimes W edge)
local notation "clock" => ((S).orderIsoOfFin rfl)

theorem enters_mem (v : V) (j : Fin (L+1)) : W.enter v j ∈ S :=
  Finset.mem_union_left _ (Finset.mem_union_left _
    (Finset.mem_image.mpr ⟨⟨v,j⟩,Finset.mem_univ _,rfl⟩))

theorem close_mem (v : V) : W.close v ∈ S :=
  Finset.mem_union_left _ (Finset.mem_union_right _
    (Finset.mem_image.mpr ⟨v,Finset.mem_univ _,rfl⟩))

theorem edge_mem (i : Fin M) : edge i ∈ S :=
  Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)

def eventAt (t : Fin (S).card) : Fin T := (clock t).val

def clip (t : Fin T) (h : t ∈ S) : Fin (S).card :=
  (clock).symm ⟨t,h⟩

/-- Delete unused fine slots from the actual timeline. Retain every
introduction, closing implication and old edge's emission time. -/
def compactWalk : Walk V L (S).card where
  enter := fun v j => clip W edge (W.enter v j) (enters_mem W edge v j)
  close := fun v => clip W edge (W.close v) (close_mem W edge v)
  increasing := fun v _ _ h => (clock).symm.strictMono (W.increasing v h)
  beforeClose := fun v j => (clock).symm.monotone (W.beforeClose v j)
  serial := by
    intro v w j k hj hk eq
    exact W.serial v w j k hj hk
      (congrArg Subtype.val ((clock).symm.injective eq))

theorem compact_alive (t : Fin (S).card) (x : CycleCopy V L) :
    Alive (compactWalk W edge) t x ↔ Alive W (eventAt W edge t) x := by
  have ht : clip W edge (eventAt W edge t) (clock t).property = t :=
    (clock).symm_apply_apply t
  have eq (u : Fin T) (hu : u ∈ S) :
      (clip W edge u hu ≤ t ↔ u ≤ eventAt W edge t) ∧
      (t ≤ clip W edge u hu ↔ eventAt W edge t ≤ u) := by
    constructor
    · conv_lhs => rw [← ht]
      exact (clock).symm.le_iff_le
    · conv_lhs => rw [← ht]
      exact (clock).symm.le_iff_le
  unfold Alive stop
  split
  · simp only [compactWalk]
    rw [(eq _ _).1,(eq _ _).2]
  · simp only [compactWalk]
    rw [(eq _ _).1,(eq _ _).2]

theorem covered_compact_edge (i : Fin M) (x : CycleCopy V L) (h : Alive W (edge i) x) :
    Alive (compactWalk W edge) (clip W edge (edge i) (edge_mem W edge i)) x := by
  apply (compact_alive W edge _ x).mpr
  simpa [eventAt,clip] using h

#print axioms event_bound
#print axioms compactWalk
#print axioms compact_alive
#print axioms covered_compact_edge

end WidthPaper.SignedLift
