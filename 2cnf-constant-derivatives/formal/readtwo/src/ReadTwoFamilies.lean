import ReadTwoFibres
import ReadTwoEvent

namespace WidthPaper.ReadTwo

open CopyParity (Cube Bit project AgreesOutside)

def assign {α : Type} (loc : Slots α) (outside : Cube α) (row : Row) : Cube α :=
  fun v => (loc v).elim (outside v) row

def Vacant {α : Type} (loc : Slots α) (j : Fin 3) : Prop := ∀ v, loc v ≠ some j

def Different {α : Type} (loc : Slots α) : Prop :=
  ∀ {v w j}, loc v = some j → loc w = some j → v = w

def Detached {α : Type} (loc : Slots α) (S : Finset α) : Prop :=
  ∀ v ∈ S, loc v = none

def Irrelevant {α : Type} [DecidableEq α] (f : Cube α → Bit) (v : α) : Prop :=
  ∀ a b, f (Function.update a v b) = f a

variable {α : Type} [Fintype α] [DecidableEq α]

noncomputable def response (f : Cube α → Bit) (S : Finset α)
    (loc : Slots α) (a : Cube α) : Table :=
  fun r => toBool (project f S (assign loc a r))

noncomputable def family (f : Cube α → Bit) (S : Finset α) (loc : Slots α) : Family :=
  responseFamily (response f S loc)

private theorem project_irrelevant {f : Cube α → Bit} {v : α}
    (hf : Irrelevant f v) (S : Finset α) (a : Cube α) (b : Bool) :
    project f S (Function.update a v b) = project f S a := by
  simp only [project_eq_powerset]
  apply Finset.sum_congr rfl
  intro T _
  by_cases hv : v ∈ S
  · congr 1
    funext u
    by_cases h : u = v
    · subst u
      simp [substitute, hv]
    · simp [substitute, Function.update_of_ne h]
  · have h : substitute S T (Function.update a v b) =
        Function.update (substitute S T a) v b := by
      funext u
      by_cases e : u = v
      · subst u
        simp [substitute, hv]
      · simp [substitute, Function.update_of_ne e]
    rw [h, hf]

omit [Fintype α] in
private theorem assign_forget {loc : Slots α} {v : α} {j : Fin 3}
    (h : loc v = some j) (inj : Different loc) (a : Cube α) (b : Bool) (r : Row) :
    assign loc a (Function.update r j b) =
      assign (Function.update loc v none) (Function.update a v b) r := by
  funext u
  by_cases e : u = v
  · subst u
    simp [assign, h]
  · have hj : loc u ≠ some j := fun hu => e (inj hu h)
    cases k : loc u with
    | none => simp [assign, Function.update_of_ne e, k]
    | some l =>
      have hl : l ≠ j := by intro he; subst l; exact hj k
      simp [assign, Function.update_of_ne e, Function.update_of_ne hl, k]

omit [Fintype α] in
private theorem assign_forget_alt {loc : Slots α} {v : α} {j : Fin 3}
    (h : loc v = some j) (inj : Different loc) (a : Cube α) (b : Bool) (r : Row) :
    assign loc a (Function.update r j b) =
      Function.update (assign (Function.update loc v none) a r) v b := by
  rw [assign_forget h inj]
  funext u
  by_cases e : u = v
  · subst u
    simp [assign]
  · simp [assign, Function.update_of_ne e]

theorem introduce_family (f : Cube α → Bit) (S : Finset α) (loc : Slots α)
    (v : α) (j : Fin 3) (_hv : loc v = none) (hj : Vacant loc j) (hf : Irrelevant f v) :
    (family f S loc).image (fun t => slice t j false) =
      family f S (Function.update loc v (some j)) := by
  classical
  unfold family responseFamily
  rw [Finset.image_image]
  apply Finset.image_congr
  intro a _
  funext r
  change toBool (project f S (assign loc a (Function.update r j false))) =
    toBool (project f S (assign (Function.update loc v (some j)) a r))
  have h₁ : assign loc a (Function.update r j false) = assign loc a r := by
    funext u
    cases h : loc u with
    | none => simp [assign, h]
    | some k =>
      have hk : k ≠ j := by intro e; subst k; exact hj u h
      simp [assign, h, Function.update_of_ne hk]
  have h₂ : assign (Function.update loc v (some j)) a r =
      Function.update (assign loc a r) v (r j) := by
    funext u
    by_cases e : u = v
    · subst u
      simp [assign]
    · simp [assign, Function.update_of_ne e]
  rw [h₁, h₂, project_irrelevant hf]

theorem selected_family (f : Cube α → Bit) (S : Finset α) (loc : Slots α)
    (v : α) (j : Fin 3) (h : loc v = some j) (inj : Different loc) (hv : v ∉ S) :
    (family f S loc).image (fun t => sumOut t j) =
      family f (insert v S) (Function.update loc v none) := by
  classical
  unfold family responseFamily
  rw [Finset.image_image]
  apply Finset.image_congr
  intro a _
  funext r
  apply bit_injective
  simp only [Function.comp_apply, sumOut, slice, response, bit_xor, bit_toBool,
    assign_forget_alt h inj, project_insert f S _ hv]

theorem external_family (f : Cube α → Bit) (S : Finset α) (loc : Slots α)
    (v : α) (j : Fin 3) (h : loc v = some j) (inj : Different loc) :
    (family f S loc).image (fun t => slice t j false) ∪
        (family f S loc).image (fun t => slice t j true) =
      family f S (Function.update loc v none) := by
  classical
  ext t
  simp only [family, responseFamily, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
  have e (a : Cube α) (b : Bool) :
      slice (response f S loc a) j b =
        response f S (Function.update loc v none) (Function.update a v b) := by
    funext r
    simp only [slice, response, assign_forget h inj]
  constructor
  · rintro (⟨q,⟨a,rfl⟩,hq⟩ | ⟨q,⟨a,rfl⟩,hq⟩)
    · exact ⟨Function.update a v false, (e a false).symm.trans hq⟩
    · exact ⟨Function.update a v true, (e a true).symm.trans hq⟩
  · rintro ⟨a,rfl⟩
    have ha : Function.update a v (a v) = a := Function.update_eq_self v a
    cases hb : a v with
    | false =>
      exact Or.inl ⟨response f S loc a,⟨a,rfl⟩,by rw [e, ← hb, ha]⟩
    | true =>
      exact Or.inr ⟨response f S loc a,⟨a,rfl⟩,by rw [e, ← hb, ha]⟩

def Hosted (loc : Slots α) (g : Cube α → Bool) (t : Table) : Prop :=
  ∀ a r, g (assign loc a r) = t r

theorem clause_family (f : Cube α → Bit) (g : Cube α → Bool) (S : Finset α)
    (loc : Slots α) (t : Table) (hg : Independent (fun a => bit (g a)) S)
    (ht : Hosted loc g t) :
    (family f S loc).image (fun q r => q r && t r) =
      family (fun a => f a * bit (g a)) S loc := by
  classical
  unfold family responseFamily
  rw [Finset.image_image]
  apply Finset.image_congr
  intro a _
  funext r
  apply bit_injective
  simp only [Function.comp_apply, response, bit_and, bit_toBool, project_mul _ _ _ _ hg, ht a r]

#print axioms clause_family
#print axioms introduce_family
#print axioms selected_family
#print axioms external_family

end WidthPaper.ReadTwo

