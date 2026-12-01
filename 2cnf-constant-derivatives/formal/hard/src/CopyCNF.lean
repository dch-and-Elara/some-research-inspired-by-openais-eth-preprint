import CopyParity

open scoped Classical

namespace CopyParity.CNF

abbrev Literal (α : Type*) := α × Bool
abbrev Clause (α : Type*) := Literal α × Literal α
abbrev Formula (α : Type*) := List (Clause α)

def litHolds {α : Type*} (a : Cube α) (l : Literal α) : Prop := a l.1 = l.2

def clauseHolds {α : Type*} (a : Cube α) (c : Clause α) : Prop :=
  litHolds a c.1 ∨ litHolds a c.2

def Satisfies {α : Type*} (F : Formula α) (a : Cube α) : Prop :=
  ∀ c ∈ F, clauseHolds a c

noncomputable def indicator {α : Type*} (F : Formula α) (a : Cube α) : Bit :=
  if Satisfies F a then 1 else 0

def renameLiteral {α β : Type*} (f : α → β) (l : Literal α) : Literal β :=
  (f l.1, l.2)

def renameClause {α β : Type*} (f : α → β) (c : Clause α) : Clause β :=
  (renameLiteral f c.1, renameLiteral f c.2)

def equalClauses {α : Type*} (x y : α) : Formula α :=
  [((x, false), (y, true)), ((x, true), (y, false))]

theorem satisfies_equalClauses {α : Type*} (a : Cube α) (x y : α) :
    Satisfies (equalClauses x y) a ↔ a x = a y := by
  cases hx : a x <;> cases hy : a y <;>
    simp [Satisfies, equalClauses, clauseHolds, litHolds, hx, hy]

theorem satisfies_rename {α β : Type*} (F : Formula α) (f : α → β) (a : Cube β) :
    Satisfies (F.map (renameClause f)) a ↔ Satisfies F (a ∘ f) := by
  constructor
  · intro h c hc
    exact h _ (List.mem_map.mpr ⟨c, hc, rfl⟩)
  · intro h c hc
    obtain ⟨c', hc', rfl⟩ := List.mem_map.mp hc
    exact h c' hc'

theorem satisfies_append {α : Type*} (F G : Formula α) (a : Cube α) :
    Satisfies (F ++ G) a ↔ Satisfies F a ∧ Satisfies G a := by
  constructor
  · intro h
    exact ⟨fun c hc => h c (List.mem_append_left G hc),
      fun c hc => h c (List.mem_append_right F hc)⟩
  · rintro ⟨hF, hG⟩ c hc
    exact (List.mem_append.mp hc).elim (hF c) (hG c)

theorem satisfies_flatMap {α β : Type*} (xs : List β) (f : β → Formula α) (a : Cube α) :
    Satisfies (xs.flatMap f) a ↔ ∀ x ∈ xs, Satisfies (f x) a := by
  constructor
  · intro h x hx c hc
    exact h c (List.mem_flatMap.mpr ⟨x, hx, hc⟩)
  · intro h c hc
    obtain ⟨x, hx, hc⟩ := List.mem_flatMap.mp hc
    exact h x hx c hc

variable {ι : Type*} {V : ι → Type*} [Fintype ι] [∀ i, Fintype (V i)]
    [∀ i, Nonempty (V i)]

noncomputable def representative (i : ι) : Copy V := ⟨i, anchor (V := V) i⟩

/-- Rename original variables to anchors and add two equality clauses per copy. -/
noncomputable def liftFormula (F : Formula ι) : Formula (Copy V) :=
  F.map (renameClause (representative (V := V))) ++
    (Finset.univ : Finset (Copy V)).toList.flatMap
      (fun j => equalClauses j (representative j.1))

theorem satisfies_liftFormula (F : Formula ι) (b : Cube (Copy V)) :
    Satisfies (liftFormula F) b ↔ Satisfies F (readBase b) ∧
      ∀ j, b j = readBase b j.1 := by
  rw [liftFormula, satisfies_append, satisfies_rename, satisfies_flatMap]
  change (Satisfies F (readBase b) ∧ _) ↔ _
  exact and_congr_right (fun _ => by simp [satisfies_equalClauses, readBase, representative])

omit [Fintype ι] [∀ i, Fintype (V i)] in
theorem copy_eq_readBase_iff_diagonal (b : Cube (Copy V)) :
    (∀ j, b j = readBase b j.1) ↔ ∃ x : Cube ι, diagonal x = b := by
  constructor
  · intro h
    exact ⟨readBase b, funext fun j => (h j).symm⟩
  · rintro ⟨x, rfl⟩ j
    rfl

theorem indicator_liftFormula (F : Formula ι) :
    indicator (liftFormula (V := V) F) = lift (indicator F) := by
  funext b
  have hiff := (satisfies_liftFormula F b).trans
    (and_congr_right fun _ => copy_eq_readBase_iff_diagonal b)
  by_cases hd : ∃ x : Cube ι, diagonal x = b
  · simp [indicator, lift, hd, hiff]
  · simp [indicator, lift, hd, hiff]

theorem formula_one_budget_iff (F : Formula ι) (B : ℕ) :
    (∃ S : Finset (Copy V), S.card ≤ B ∧ Constant (project (indicator (liftFormula F)) S) 1) ↔
    ∃ T : Finset ι, Fintype.card (Copy V) - Fintype.card ι + T.card ≤ B ∧
      Constant (project (indicator F) T) 1 := by
  rw [indicator_liftFormula]
  exact one_budget_iff (indicator F) B

theorem formula_zero_budget_iff_uniform (F : Formula ι) (B L : ℕ)
    (hL : ∀ i, Fintype.card (V i) = L) :
    (∃ S : Finset (Copy V), S.card ≤ B ∧ Constant (project (indicator (liftFormula F)) S) 0) ↔
    ∃ T : Finset ι, L * T.card ≤ B ∧ Constant (project (indicator F) T) 0 := by
  rw [indicator_liftFormula]
  exact zero_budget_iff_uniform (indicator F) B L hL

end CopyParity.CNF

