import Gadget
import Init.Data.Nat.Bitwise.Lemmas
import Mathlib.Data.Nat.Log

namespace CrownGadget

variable {m : ℕ} {β : Type*}

private theorem high_bit_zero {n q : ℕ} (h : n < 2 ^ q) : n.testBit q = false := by
  simp [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt h]

/-- The two orientations at each of the low ceil(log₂ m) bit positions
cover unequal indices, and each such rectangle excludes the diagonal. -/
theorem index_neq_iff_bit_rectangle (i j : Fin m) :
    i ≠ j ↔ ∃ p : Fin (Nat.clog 2 m), ∃ b : Bool,
      i.val.testBit p = b ∧ j.val.testBit p = !b := by
  constructor
  · intro hij
    have hdiff : ∃ p : Fin (Nat.clog 2 m), i.val.testBit p ≠ j.val.testBit p := by
      by_contra! hs
      apply hij
      apply Fin.ext
      apply Nat.eq_of_testBit_eq
      intro q
      by_cases hq : q < Nat.clog 2 m
      · exact hs ⟨q, hq⟩
      · have hm : m ≤ 2 ^ Nat.clog 2 m :=
          (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mp le_rfl
        have hp : m ≤ 2 ^ q := hm.trans (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_gt hq))
        rw [high_bit_zero (i.isLt.trans_le hp),
          high_bit_zero (j.isLt.trans_le hp)]
    obtain ⟨p, hp⟩ := hdiff
    refine ⟨p, i.val.testBit p, rfl, ?_⟩
    cases hi : i.val.testBit p <;> cases hj : j.val.testBit p <;> simp_all
  · rintro ⟨p, b, hi, hj⟩ he
    subst j
    exact (Bool.not_ne_self b) (hj.symm.trans hi)

/-- Markers, auxiliary originals, and the other originals (including the
dummy) are distinct by construction. -/
abbrev CrownVertex (m : ℕ) (β : Type*) := Fin m ⊕ (Fin m ⊕ β)

abbrev CrownRectangle (m : ℕ) := Option (Fin (Nat.clog 2 m) × Bool)

def CrownEdge : CrownVertex m β → CrownVertex m β → Prop
  | .inl i, .inr (.inl j) => i ≠ j
  | .inl _, .inr (.inr _) => True
  | _, _ => False

private noncomputable def markersAt (p : Fin (Nat.clog 2 m)) (b : Bool) :
    Finset (CrownVertex m β) := by
  classical
  exact (Finset.univ.filter (fun i : Fin m => i.val.testBit p = b)).image Sum.inl

private noncomputable def auxiliariesAt (p : Fin (Nat.clog 2 m)) (b : Bool) :
    Finset (CrownVertex m β) := by
  classical
  exact (Finset.univ.filter (fun i : Fin m => i.val.testBit p = b)).image
    (fun j => Sum.inr (Sum.inl j))

private noncomputable def allMarkers : Finset (CrownVertex m β) := by
  classical
  exact (Finset.univ : Finset (Fin m)).image Sum.inl

private noncomputable def otherOriginals [Fintype β] : Finset (CrownVertex m β) := by
  classical
  exact (Finset.univ : Finset β).image (fun y => Sum.inr (Sum.inr y))

/-- The extra rectangle joins all markers to all non-auxiliary originals.
The other rectangles join opposing bits at one shared index position. -/
noncomputable def crownRectangles (m : ℕ) (β : Type*) [Fintype β] :
    CrownRectangle m → Rectangle (CrownVertex m β)
  | none => ⟨allMarkers, otherOriginals⟩
  | some (p, b) => ⟨markersAt p b, auxiliariesAt p (!b)⟩

private theorem mem_markersAt {p : Fin (Nat.clog 2 m)} {b : Bool} {x : CrownVertex m β} :
    x ∈ markersAt p b ↔ ∃ i : Fin m, i.val.testBit p = b ∧ Sum.inl i = x := by
  classical
  simp [markersAt]

private theorem mem_auxiliariesAt {p : Fin (Nat.clog 2 m)} {b : Bool} {x : CrownVertex m β} :
    x ∈ auxiliariesAt p b ↔ ∃ i : Fin m, i.val.testBit p = b ∧ Sum.inr (Sum.inl i) = x := by
  classical
  simp [auxiliariesAt]

/-- Edge-exact cover of the crown, with no assumption about assignment
values and no uniqueness assumption for the covering rectangle. -/
theorem crown_rectangles_cover [Fintype β] (x y : CrownVertex m β) :
    UnionEdge (crownRectangles m β) x y ↔ CrownEdge x y := by
  classical
  constructor
  · rintro ⟨q, hx, hy⟩
    cases q with
    | none =>
        change x ∈ allMarkers at hx
        change y ∈ otherOriginals at hy
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
        obtain ⟨o, _, rfl⟩ := Finset.mem_image.mp hy
        trivial
    | some q =>
        rcases q with ⟨p, b⟩
        obtain ⟨i, hi, rfl⟩ := mem_markersAt.mp hx
        obtain ⟨j, hj, rfl⟩ := mem_auxiliariesAt.mp hy
        exact (index_neq_iff_bit_rectangle i j).mpr ⟨p, b, hi, hj⟩
  · intro h
    rcases x with i | x
    · rcases y with y | y
      · exact False.elim h
      · rcases y with j | o
        · obtain ⟨p, b, hi, hj⟩ := (index_neq_iff_bit_rectangle i j).mp h
          exact ⟨some (p, b), mem_markersAt.mpr ⟨i, hi, rfl⟩,
            mem_auxiliariesAt.mpr ⟨j, hj, rfl⟩⟩
        · exact ⟨none, Finset.mem_image_of_mem _ (Finset.mem_univ _),
            Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
    · cases y <;> exact False.elim h

theorem crown_rectangle_count (m : ℕ) :
    Fintype.card (CrownRectangle m) = 2 * Nat.clog 2 m + 1 := by
  simp [CrownRectangle, Nat.mul_comm]

theorem crown_helper_count (m : ℕ) :
    Fintype.card (CrownRectangle m × Fin 3) = 3 * (2 * Nat.clog 2 m + 1) := by
  rw [Fintype.card_prod, crown_rectangle_count, Fintype.card_fin, Nat.mul_comm]

/-- A single exact parity certificate for the compressed crown and every
fixed assignment to its old variables. -/
theorem compressed_crown_parity [Fintype β] (s : CrownVertex m β → Bool) (P : Prop) :
    (∑ h : CrownRectangle m → HelperState,
      indicator (P ∧ Satisfies (GadgetEdge (crownRectangles m β)) (extend s h))) =
      indicator (P ∧ Satisfies CrownEdge s) := by
  have he : UnionEdge (crownRectangles m β) = (CrownEdge : CrownVertex m β → _ → _) :=
    funext fun x => funext fun y => propext (crown_rectangles_cover x y)
  rw [← he]
  exact replacement_parity (crownRectangles m β) s P

end CrownGadget
