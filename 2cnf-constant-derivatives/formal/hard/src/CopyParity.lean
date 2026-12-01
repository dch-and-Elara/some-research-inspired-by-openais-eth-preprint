import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

open scoped BigOperators Classical

namespace CopyParity

abbrev Bit := ZMod 2
abbrev Cube (α : Type*) := α → Bool

def AgreesOutside {α : Type*} (S : Finset α) (x b : Cube α) : Prop :=
  ∀ j, j ∉ S → x j = b j

/-- Sum over the fiber of the prescribed exterior assignment. -/
noncomputable def project {α : Type*} [Fintype α] (F : Cube α → Bit)
    (S : Finset α) (b : Cube α) : Bit :=
  ∑ x : Cube α, if AgreesOutside S x b then F x else 0

def Constant {α : Type*} (F : Cube α → Bit) (c : Bit) : Prop :=
  ∀ b, F b = c

theorem project_congr_outside {α : Type*} [Fintype α] (F : Cube α → Bit)
    (S : Finset α) {b c : Cube α} (h : AgreesOutside S b c) :
    project F S b = project F S c := by
  unfold project
  apply Finset.sum_congr rfl
  intro x _
  have he : AgreesOutside S x b ↔ AgreesOutside S x c :=
    ⟨fun hx j hj => (hx j hj).trans (h j hj),
     fun hx j hj => (hx j hj).trans (h j hj).symm⟩
  simp only [he]

@[simp] theorem project_empty {α : Type*} [Fintype α] (F : Cube α → Bit)
    (b : Cube α) : project F ∅ b = F b := by
  classical
  have he (x : Cube α) : AgreesOutside ∅ x b ↔ x = b := by
    simp [AgreesOutside, funext_iff]
  simp [project, he]

variable {ι : Type*} {V : ι → Type*}

abbrev Copy (V : ι → Type*) := Sigma V

def diagonal (b : Cube ι) : Cube (Copy V) := fun j => b j.1

variable [∀ i, Nonempty (V i)]

noncomputable def anchor (i : ι) : V i := Classical.choice (inferInstance : Nonempty (V i))

noncomputable def readBase (b : Cube (Copy V)) : Cube ι :=
  fun i => b ⟨i, anchor (V := V) i⟩

@[simp] theorem readBase_diagonal (x : Cube ι) :
    readBase (diagonal (V := V) x) = x := rfl

theorem diagonal_injective : Function.Injective (diagonal (V := V)) :=
  fun _ _ h => congrArg readBase h

noncomputable def lift (F : Cube ι → Bit) (b : Cube (Copy V)) : Bit :=
  if ∃ x, diagonal (V := V) x = b then F (readBase b) else 0

@[simp] theorem lift_diagonal (F : Cube ι → Bit) (x : Cube ι) :
    lift F (diagonal (V := V) x) = F x := by
  simp [lift, show ∃ y, diagonal (V := V) y = diagonal x from ⟨x, rfl⟩]

theorem lift_off_diagonal (F : Cube ι → Bit) (b : Cube (Copy V))
    (h : ¬ ∃ x, diagonal (V := V) x = b) : lift F b = 0 := by
  simp [lift, h]

variable [Fintype ι] [∀ i, Fintype (V i)]

noncomputable def fullGroups (S : Finset (Copy V)) : Finset ι :=
  Finset.univ.filter fun i => ∀ v : V i, (⟨i, v⟩ : Copy V) ∈ S

omit [∀ i, Nonempty (V i)] in
@[simp] theorem mem_fullGroups (S : Finset (Copy V)) (i : ι) :
    i ∈ fullGroups S ↔ ∀ v : V i, (⟨i, v⟩ : Copy V) ∈ S := by
  simp [fullGroups]

def Compatible (S : Finset (Copy V)) (b : Cube (Copy V)) : Prop :=
  ∀ i (u v : V i), (⟨i, u⟩ : Copy V) ∉ S → (⟨i, v⟩ : Copy V) ∉ S →
    b ⟨i, u⟩ = b ⟨i, v⟩

def AtMostOneFree (S : Finset (Copy V)) : Prop :=
  ∀ i (u v : V i), (⟨i, u⟩ : Copy V) ∉ S → (⟨i, v⟩ : Copy V) ∉ S → u = v

noncomputable def decode (S : Finset (Copy V)) (b : Cube (Copy V)) : Cube ι :=
  fun i => if h : ∃ v : V i, (⟨i, v⟩ : Copy V) ∉ S then b ⟨i, h.choose⟩ else false

omit [∀ i, Nonempty (V i)] [Fintype ι] in
theorem decode_free {S : Finset (Copy V)} {b : Cube (Copy V)}
    (hb : Compatible S b) {i : ι} {v : V i} (hv : (⟨i, v⟩ : Copy V) ∉ S) :
    decode S b i = b ⟨i, v⟩ := by
  have h : ∃ w : V i, (⟨i, w⟩ : Copy V) ∉ S := ⟨v, hv⟩
  rw [decode, dif_pos h]
  exact hb i h.choose v h.choose_spec hv

omit [∀ i, Nonempty (V i)] [Fintype ι] [∀ i, Fintype (V i)] in
theorem compatible_diagonal (S : Finset (Copy V)) (x : Cube ι) :
    Compatible S (diagonal x) :=
  fun _ _ _ _ _ => rfl

omit [∀ i, Nonempty (V i)] [Fintype ι] in
theorem compatible_iff_agrees_diagonal (S : Finset (Copy V)) (b : Cube (Copy V)) :
    Compatible S b ↔ ∃ x : Cube ι, AgreesOutside S (diagonal x) b := by
  constructor
  · intro h
    exact ⟨decode S b, fun j hj => decode_free h hj⟩
  · rintro ⟨x, hx⟩ i u v hu hv
    exact (hx ⟨i, u⟩ hu).symm.trans (hx ⟨i, v⟩ hv)

omit [∀ i, Nonempty (V i)] in
theorem agreesOutside_diagonal_iff {S : Finset (Copy V)} {b : Cube (Copy V)}
    (hb : Compatible S b) (x : Cube ι) :
    AgreesOutside S (diagonal x) b ↔ AgreesOutside (fullGroups S) x (decode S b) := by
  constructor
  · intro h i hi
    have hfree : ∃ v : V i, (⟨i, v⟩ : Copy V) ∉ S := by
      simpa only [mem_fullGroups, not_forall] using hi
    obtain ⟨v, hv⟩ := hfree
    exact (h ⟨i, v⟩ hv).trans (decode_free hb hv).symm
  · intro h j hj
    have hi : j.1 ∉ fullGroups S := fun hh => hj ((mem_fullGroups S j.1).mp hh j.2)
    exact (h j.1 hi).trans (decode_free hb hj)

theorem project_lift_sum (F : Cube ι → Bit) (S : Finset (Copy V)) (b : Cube (Copy V)) :
    project (lift F) S b =
      ∑ x : Cube ι, if AgreesOutside S (diagonal x) b then F x else 0 := by
  letI : DecidableEq (Copy V) := fun a b => Classical.propDecidable (a = b)
  let e : Cube ι ↪ Cube (Copy V) := ⟨diagonal, diagonal_injective⟩
  unfold project
  calc
    _ = ∑ a ∈ Finset.univ.map e, if AgreesOutside S a b then lift F a else 0 := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro a _ ha
      have h : ¬ ∃ x, diagonal (V := V) x = a := by
        rintro ⟨x, hx⟩
        exact ha (Finset.mem_map.mpr ⟨x, Finset.mem_univ _, hx⟩)
      simp [lift_off_diagonal F a h]
    _ = _ := by simp [Finset.sum_map, e]

theorem project_lift_of_compatible (F : Cube ι → Bit) {S : Finset (Copy V)}
    {b : Cube (Copy V)} (h : Compatible S b) :
    project (lift F) S b = project F (fullGroups S) (decode S b) := by
  rw [project_lift_sum, project]
  apply Finset.sum_congr rfl
  intro x _
  simp only [agreesOutside_diagonal_iff h]

theorem project_lift_of_conflict (F : Cube ι → Bit) {S : Finset (Copy V)}
    {b : Cube (Copy V)} (h : ¬ Compatible S b) : project (lift F) S b = 0 := by
  rw [project_lift_sum]
  refine Finset.sum_eq_zero (fun x _ => ?_)
  have hx : ¬ AgreesOutside S (diagonal x) b :=
    fun hc => h ((compatible_iff_agrees_diagonal S b).mpr ⟨x, hc⟩)
  simp [hx]

theorem project_lift_cases (F : Cube ι → Bit) (S : Finset (Copy V)) (b : Cube (Copy V)) :
    project (lift F) S b =
      if Compatible S b then project F (fullGroups S) (decode S b) else 0 := by
  by_cases h : Compatible S b
  · simpa only [if_pos h] using project_lift_of_compatible F h
  · simpa only [if_neg h] using project_lift_of_conflict F h

theorem project_lift_at_diagonal (F : Cube ι → Bit) (S : Finset (Copy V)) (x : Cube ι) :
    project (lift F) S (diagonal x) = project F (fullGroups S) x := by
  rw [project_lift_of_compatible F (compatible_diagonal S x)]
  apply project_congr_outside
  intro i hi
  have hfree : ∃ v : V i, (⟨i, v⟩ : Copy V) ∉ S := by
    simpa only [mem_fullGroups, not_forall] using hi
  obtain ⟨v, hv⟩ := hfree
  exact decode_free (compatible_diagonal S x) hv

theorem zero_iff (F : Cube ι → Bit) (S : Finset (Copy V)) :
    Constant (project (lift F) S) 0 ↔ Constant (project F (fullGroups S)) 0 := by
  constructor
  · intro h x
    rw [← project_lift_at_diagonal F S x]
    exact h (diagonal x)
  · intro h b
    by_cases hc : Compatible S b
    · rw [project_lift_of_compatible F hc]
      exact h _
    · exact project_lift_of_conflict F hc

omit [∀ i, Nonempty (V i)] [Fintype ι] [∀ i, Fintype (V i)] in
theorem atMostOneFree_iff_allCompatible (S : Finset (Copy V)) :
    AtMostOneFree S ↔ ∀ b, Compatible S b := by
  constructor
  · intro h b i u v hu hv
    rw [h i u v hu hv]
  · intro h i u v hu hv
    let b : Cube (Copy V) := fun j => decide (j = (⟨i, u⟩ : Copy V))
    have hb := h b i u v hu hv
    by_contra he
    have hs : (⟨i, v⟩ : Copy V) ≠ ⟨i, u⟩ := by
      simpa only [ne_eq, Sigma.mk.inj_iff, heq_eq_eq, true_and] using Ne.symm he
    simp [b, hs] at hb

theorem exists_zero_of_two_free (F : Cube ι → Bit) {S : Finset (Copy V)}
    (h : ¬ AtMostOneFree S) : ∃ b, project (lift F) S b = 0 := by
  rw [atMostOneFree_iff_allCompatible] at h
  obtain ⟨b, hb⟩ := not_forall.mp h
  exact ⟨b, project_lift_of_conflict F hb⟩

theorem one_iff (F : Cube ι → Bit) (S : Finset (Copy V)) :
    Constant (project (lift F) S) 1 ↔
      AtMostOneFree S ∧ Constant (project F (fullGroups S)) 1 := by
  constructor
  · intro h
    refine ⟨?_, fun x => ?_⟩
    · by_contra hg
      obtain ⟨b, hb⟩ := exists_zero_of_two_free F hg
      exact zero_ne_one (hb.symm.trans (h b))
    · rw [← project_lift_at_diagonal F S x]
      exact h (diagonal x)
  · rintro ⟨h, hF⟩ b
    rw [project_lift_of_compatible F ((atMostOneFree_iff_allCompatible S).mp h b)]
    exact hF _

theorem fullGroups_nonempty_of_zero (F : Cube ι → Bit) (S : Finset (Copy V))
    (hF : ¬ Constant F 0) (h : Constant (project (lift F) S) 0) :
    (fullGroups S).Nonempty := by
  by_contra hn
  have he := Finset.not_nonempty_iff_eq_empty.mp hn
  apply hF
  intro x
  simpa [he] using (zero_iff F S).mp h x

theorem fullGroups_nonempty_of_one (F : Cube ι → Bit) (S : Finset (Copy V))
    (hF : ¬ Constant F 1) (h : Constant (project (lift F) S) 1) :
    (fullGroups S).Nonempty := by
  by_contra hn
  have he := Finset.not_nonempty_iff_eq_empty.mp hn
  apply hF
  intro x
  simpa [he] using (one_iff F S).mp h |>.2 x


noncomputable def freeCopies (S : Finset (Copy V)) (i : ι) : Finset (V i) :=
  Finset.univ.filter fun v => (⟨i, v⟩ : Copy V) ∉ S

omit [∀ i, Nonempty (V i)] [Fintype ι] in
@[simp] theorem mem_freeCopies (S : Finset (Copy V)) (i : ι) (v : V i) :
    v ∈ freeCopies S i ↔ (⟨i, v⟩ : Copy V) ∉ S := by
  simp [freeCopies]

omit [∀ i, Nonempty (V i)] in
theorem freeCopies_card {S : Finset (Copy V)} (h : AtMostOneFree S) (i : ι) :
    (freeCopies S i).card = if i ∈ fullGroups S then 0 else 1 := by
  by_cases hi : i ∈ fullGroups S
  · rw [if_pos hi, Finset.card_eq_zero]
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro v hv
    exact (mem_freeCopies S i v).mp hv ((mem_fullGroups S i).mp hi v)
  · rw [if_neg hi, Finset.card_eq_one]
    have hfree : ∃ v : V i, (⟨i, v⟩ : Copy V) ∉ S := by
      simpa only [mem_fullGroups, not_forall] using hi
    obtain ⟨v, hv⟩ := hfree
    refine ⟨v, Finset.ext fun u => ?_⟩
    simp only [mem_freeCopies, Finset.mem_singleton]
    exact ⟨fun hu => h i u v hu hv, fun he => he ▸ hv⟩

theorem card_base_le_card_copy : Fintype.card ι ≤ Fintype.card (Copy V) :=
  Fintype.card_le_of_injective (fun i : ι => (⟨i, anchor (V := V) i⟩ : Copy V))
    (fun _ _ eq => congrArg Sigma.fst eq)

theorem card_of_atMostOneFree {S : Finset (Copy V)} (h : AtMostOneFree S) :
    S.card = Fintype.card (Copy V) - Fintype.card ι + (fullGroups S).card := by
  have hσ : (Finset.univ : Finset ι).sigma (freeCopies S) = Finset.univ \ S := by
    ext ⟨i, v⟩
    simp [Finset.mem_sigma]
  have hc : ((Finset.univ : Finset (Copy V)) \ S).card =
      ((Finset.univ : Finset ι) \ fullGroups S).card := by
    rw [← hσ, Finset.card_sigma]
    simp_rw [freeCopies_card h]
    calc
      _ = ∑ i : ι, if i ∉ fullGroups S then 1 else 0 := by
        apply Finset.sum_congr rfl
        intro i _
        by_cases hi : i ∈ fullGroups S <;> simp [hi]
      _ = _ := by
        rw [← Finset.card_filter]
        congr 1
        ext i
        simp
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),
      Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
      Finset.card_univ] at hc
  have hn := card_base_le_card_copy (V := V)
  have hS : S.card ≤ Fintype.card (Copy V) := Finset.card_le_univ S
  have hT : (fullGroups S).card ≤ Fintype.card ι := Finset.card_le_univ _
  omega

/-- Selection of exactly the copies in the indicated groups. -/
noncomputable def whole (T : Finset ι) : Finset (Copy V) :=
  T.sigma fun _ => Finset.univ

omit [∀ i, Nonempty (V i)] [Fintype ι] in
@[simp] theorem mem_whole (T : Finset ι) (j : Copy V) : j ∈ whole T ↔ j.1 ∈ T := by
  simp [whole, Finset.mem_sigma]

@[simp] theorem fullGroups_whole (T : Finset ι) : fullGroups (whole (V := V) T) = T := by
  ext i
  simp only [mem_fullGroups, mem_whole]
  exact ⟨fun h => h (anchor (V := V) i), fun h _ => h⟩

omit [∀ i, Nonempty (V i)] in
theorem whole_fullGroups_subset (S : Finset (Copy V)) :
    whole (fullGroups S) ⊆ S := by
  rintro ⟨i, v⟩ h
  exact (mem_fullGroups S i).mp ((mem_whole _ _).mp h) v

omit [∀ i, Nonempty (V i)] [Fintype ι] in
theorem card_whole (T : Finset ι) : (whole (V := V) T).card = ∑ i ∈ T, Fintype.card (V i) := by
  simp [whole, Finset.card_sigma]

omit [∀ i, Nonempty (V i)] in
theorem whole_cost_le (S : Finset (Copy V)) :
    (∑ i ∈ fullGroups S, Fintype.card (V i)) ≤ S.card := by
  rw [← card_whole]
  exact Finset.card_le_card (whole_fullGroups_subset S)

omit [∀ i, Nonempty (V i)] [Fintype ι] in
theorem card_whole_uniform (L : ℕ) (hL : ∀ i, Fintype.card (V i) = L) (T : Finset ι) :
    (whole (V := V) T).card = L * T.card := by
  simp [card_whole, hL, Nat.mul_comm]

omit [∀ i, Nonempty (V i)] in
theorem uniform_cost_le (S : Finset (Copy V)) (L : ℕ)
    (hL : ∀ i, Fintype.card (V i) = L) :
    L * (fullGroups S).card ≤ S.card := by
  rw [← card_whole_uniform L hL (fullGroups S)]
  exact Finset.card_le_card (whole_fullGroups_subset S)


/-- Select everything except the anchor of each group outside T. -/
noncomputable def oneSelection (T : Finset ι) : Finset (Copy V) :=
  Finset.univ.filter fun j => j.1 ∈ T ∨ j.2 ≠ anchor (V := V) j.1

@[simp] theorem fullGroups_oneSelection (T : Finset ι) :
    fullGroups (oneSelection (V := V) T) = T := by
  ext i
  simp only [mem_fullGroups, oneSelection, Finset.mem_filter, Finset.mem_univ,
    true_and]
  exact ⟨fun h => (h (anchor (V := V) i)).resolve_right (not_not_intro rfl),
    fun hi _ => Or.inl hi⟩

theorem atMostOneFree_oneSelection (T : Finset ι) :
    AtMostOneFree (oneSelection (V := V) T) := by
  intro i u v hu hv
  simp only [oneSelection, Finset.mem_filter, Finset.mem_univ, true_and,
    not_or, not_not] at hu hv
  exact hu.2.trans hv.2.symm

theorem one_budget_iff (F : Cube ι → Bit) (B : ℕ) :
    (∃ S : Finset (Copy V), S.card ≤ B ∧ Constant (project (lift F) S) 1) ↔
    ∃ T : Finset ι, Fintype.card (Copy V) - Fintype.card ι + T.card ≤ B ∧
      Constant (project F T) 1 := by
  constructor
  · rintro ⟨S, hB, hS⟩
    obtain ⟨hg, hp⟩ := (one_iff F S).mp hS
    exact ⟨fullGroups S, card_of_atMostOneFree hg ▸ hB, hp⟩
  · rintro ⟨T, hB, hT⟩
    refine ⟨oneSelection (V := V) T, ?_, (one_iff F _).mpr ⟨atMostOneFree_oneSelection T, ?_⟩⟩
    · simpa [card_of_atMostOneFree (atMostOneFree_oneSelection (V := V) T)] using hB
    · simpa using hT

theorem zero_budget_iff (F : Cube ι → Bit) (B : ℕ) :
    (∃ S : Finset (Copy V), S.card ≤ B ∧ Constant (project (lift F) S) 0) ↔
    ∃ T : Finset ι, (∑ i ∈ T, Fintype.card (V i)) ≤ B ∧ Constant (project F T) 0 := by
  constructor
  · rintro ⟨S, hB, hS⟩
    exact ⟨fullGroups S, (whole_cost_le S).trans hB, (zero_iff F S).mp hS⟩
  · rintro ⟨T, hB, hT⟩
    refine ⟨whole (V := V) T, ?_, (zero_iff F _).mpr ?_⟩
    · simpa only [card_whole] using hB
    · simpa only [fullGroups_whole] using hT

theorem zero_budget_iff_uniform (F : Cube ι → Bit) (B L : ℕ)
    (hL : ∀ i, Fintype.card (V i) = L) :
    (∃ S : Finset (Copy V), S.card ≤ B ∧ Constant (project (lift F) S) 0) ↔
    ∃ T : Finset ι, L * T.card ≤ B ∧ Constant (project F T) 0 := by
  simpa [hL, Nat.mul_comm] using (zero_budget_iff (V := V) F B)

end CopyParity


