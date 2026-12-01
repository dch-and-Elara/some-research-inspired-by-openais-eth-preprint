import CopyCNF
import Mathlib.Data.List.OfFn

open scoped BigOperators Classical

namespace CopyParity.CNF

abbrev CycleCopy (ι : Type*) (L : ℕ) :=
  Copy (fun _ : ι => Fin (L + 1))

/-- Each endpoint records both its original variable and its own port. -/
abbrev PortEdge (ι : Type*) (L : ℕ) := CycleCopy ι L × CycleCopy ι L

def positiveClause {α : Type*} (u v : α) : Clause α := ((u, true), (v, true))

def implicationClause {α : Type*} (u v : α) : Clause α := ((u, false), (v, true))

variable {ι : Type*} {L : ℕ}

def originalClauses (edges : List (PortEdge ι L)) : Formula ι :=
  edges.map fun e => positiveClause e.1.1 e.2.1

def portClauses (edges : List (PortEdge ι L)) : Formula (CycleCopy ι L) :=
  edges.map fun e => positiveClause e.1 e.2

/-- Exactly one implication per position, with the last position pointing to zero. -/
def groupCycle (i : ι) : Formula (CycleCopy ι L) :=
  List.ofFn (fun j : Fin L => implicationClause ⟨i, j.castSucc⟩ ⟨i, j.succ⟩) ++
    [implicationClause ⟨i, Fin.last L⟩ ⟨i, 0⟩]

@[simp] theorem groupCycle_length (i : ι) : (groupCycle (L := L) i).length = L + 1 := by
  simp [groupCycle]

theorem implicationClause_iff {α : Type*} (a : Cube α) (u v : α) :
    clauseHolds a (implicationClause u v) ↔ (a u = true → a v = true) := by
  cases hu : a u <;> cases hv : a v <;>
    simp [clauseHolds, litHolds, implicationClause, hu, hv]

/-- A linear walk plus the closing implication makes every position equivalent to zero. -/
theorem fin_implication_cycle_iff (p : Fin (L + 1) → Prop) :
    ((∀ j : Fin L, p j.castSucc → p j.succ) ∧ (p (Fin.last L) → p 0)) ↔
      ∀ j, (p j ↔ p 0) := by
  constructor
  · rintro ⟨step, close⟩
    have walk (i j : ℕ) (hij : i ≤ j) (hj : j < L + 1) :
        p ⟨i, Nat.lt_of_le_of_lt hij hj⟩ → p ⟨j, hj⟩ := by
      induction j with
      | zero =>
        obtain rfl := Nat.eq_zero_of_le_zero hij
        exact id
      | succ j ih =>
        by_cases he : i = j + 1
        · subst i
          exact id
        · intro hp
          exact step ⟨j, by omega⟩ (ih (by omega) (by omega) hp)
    intro j
    exact ⟨fun h => close (walk j.val L (by omega) (by omega) h),
      walk 0 j.val (Nat.zero_le _) j.isLt⟩
  · intro h
    exact ⟨fun j hj => (h j.succ).mpr ((h j.castSucc).mp hj),
      (h (Fin.last L)).mp⟩

theorem satisfies_groupCycle (a : Cube (CycleCopy ι L)) (i : ι) :
    Satisfies (groupCycle i) a ↔ ∀ j : Fin (L + 1), a ⟨i, j⟩ = a ⟨i, 0⟩ := by
  rw [groupCycle, satisfies_append]
  simp only [Satisfies, List.forall_mem_ofFn_iff, List.mem_singleton]
  have hlast (c : Clause (CycleCopy ι L)) :
      (∀ q, q = c → clauseHolds a q) ↔ clauseHolds a c :=
    ⟨fun h => h c rfl, fun h _ he => he ▸ h⟩
  simp only [hlast, implicationClause_iff]
  rw [fin_implication_cycle_iff (fun j => a ⟨i, j⟩ = true)]
  have he (x y : Bool) : (x = true ↔ y = true) ↔ x = y := by
    cases x <;> cases y <;> simp
  simp only [he]

theorem satisfies_ports_diagonal (edges : List (PortEdge ι L)) (x : Cube ι) :
    Satisfies (portClauses edges) (diagonal x) ↔ Satisfies (originalClauses edges) x := by
  simp only [portClauses, originalClauses, Satisfies, List.forall_mem_map]
  rfl

variable [Fintype ι]

noncomputable def cycleClauses : Formula (CycleCopy ι L) :=
  (Finset.univ : Finset ι).toList.flatMap groupCycle

/-- The positive clauses use the supplied ports. The only added clauses are the cycles. -/
noncomputable def portCycleFormula (edges : List (PortEdge ι L)) : Formula (CycleCopy ι L) :=
  portClauses edges ++ cycleClauses

theorem satisfies_cycles_iff_diagonal (a : Cube (CycleCopy ι L)) :
    Satisfies cycleClauses a ↔ ∃ x : Cube ι, diagonal x = a := by
  simp only [cycleClauses, satisfies_flatMap, Finset.mem_toList, Finset.mem_univ,
    true_implies, satisfies_groupCycle]
  constructor
  · intro h
    exact ⟨fun i => a ⟨i, 0⟩, funext fun j => (h j.1 j.2).symm⟩
  · rintro ⟨x, rfl⟩ i j
    rfl

theorem satisfies_portCycleFormula (edges : List (PortEdge ι L))
    (a : Cube (CycleCopy ι L)) :
    Satisfies (portCycleFormula edges) a ↔
      Satisfies (originalClauses edges) (readBase a) ∧ ∃ x : Cube ι, diagonal x = a := by
  rw [portCycleFormula, satisfies_append, satisfies_cycles_iff_diagonal]
  constructor
  · rintro ⟨h, ⟨x, rfl⟩⟩
    exact ⟨(satisfies_ports_diagonal edges x).mp h, ⟨x, rfl⟩⟩
  · rintro ⟨h, ⟨x, rfl⟩⟩
    exact ⟨(satisfies_ports_diagonal edges x).mpr h, ⟨x, rfl⟩⟩

theorem indicator_portCycleFormula (edges : List (PortEdge ι L)) :
    indicator (portCycleFormula edges) = lift (indicator (originalClauses edges)) := by
  funext a
  by_cases h : ∃ x : Cube ι, diagonal x = a
  · simp [indicator, lift, satisfies_portCycleFormula, h]
  · simp [indicator, lift, satisfies_portCycleFormula, h]

/-- A streaming emitter may interleave port clauses and cycle clauses. -/
theorem indicator_portCycle_of_perm (edges : List (PortEdge ι L))
    (emitted : Formula (CycleCopy ι L)) (h : emitted.Perm (portCycleFormula edges)) :
    indicator emitted = lift (indicator (originalClauses edges)) := by
  rw [← indicator_portCycleFormula edges]
  funext a
  have hs : Satisfies emitted a ↔ Satisfies (portCycleFormula edges) a :=
    ⟨fun ha c hc => ha c (h.mem_iff.mpr hc), fun ha c hc => ha c (h.mem_iff.mp hc)⟩
  simp only [indicator, hs]

theorem portCycle_project_cases (edges : List (PortEdge ι L)) (S : Finset (CycleCopy ι L))
    (b : Cube (CycleCopy ι L)) :
    project (indicator (portCycleFormula edges)) S b =
      if Compatible S b then project (indicator (originalClauses edges))
        (fullGroups S) (decode S b) else 0 := by
  rw [indicator_portCycleFormula]
  exact project_lift_cases _ S b

theorem portCycle_zero_iff (edges : List (PortEdge ι L)) (S : Finset (CycleCopy ι L)) :
    Constant (project (indicator (portCycleFormula edges)) S) 0 ↔
      Constant (project (indicator (originalClauses edges)) (fullGroups S)) 0 := by
  rw [indicator_portCycleFormula]
  exact zero_iff _ S

theorem portCycle_one_iff (edges : List (PortEdge ι L)) (S : Finset (CycleCopy ι L)) :
    Constant (project (indicator (portCycleFormula edges)) S) 1 ↔ AtMostOneFree S ∧
      Constant (project (indicator (originalClauses edges)) (fullGroups S)) 1 := by
  rw [indicator_portCycleFormula]
  exact one_iff _ S

theorem cycleCopy_card : Fintype.card (CycleCopy ι L) = Fintype.card ι * (L + 1) := by
  simp [CycleCopy, Fintype.card_sigma]

theorem portCycle_one_budget_iff (edges : List (PortEdge ι L)) (B : ℕ) :
    (∃ S : Finset (CycleCopy ι L), S.card ≤ B ∧
      Constant (project (indicator (portCycleFormula edges)) S) 1) ↔
    ∃ T : Finset ι, Fintype.card ι * (L + 1) - Fintype.card ι + T.card ≤ B ∧
      Constant (project (indicator (originalClauses edges)) T) 1 := by
  rw [indicator_portCycleFormula, ← cycleCopy_card (ι := ι) (L := L)]
  exact one_budget_iff _ B

theorem portCycle_zero_budget_iff (edges : List (PortEdge ι L)) (B : ℕ) :
    (∃ S : Finset (CycleCopy ι L), S.card ≤ B ∧
      Constant (project (indicator (portCycleFormula edges)) S) 0) ↔
    ∃ T : Finset ι, (L + 1) * T.card ≤ B ∧
      Constant (project (indicator (originalClauses edges)) T) 0 := by
  rw [indicator_portCycleFormula]
  exact zero_budget_iff_uniform _ B (L + 1) (fun _ => Fintype.card_fin _)


private theorem exists_budget_nonempty_iff {α : Type*} [Fintype α]
    {F : Cube α → Bit} {c : Bit} (hF : ¬ Constant F c) (B : ℕ) :
    (∃ S : Finset α, S.Nonempty ∧ S.card ≤ B ∧ Constant (project F S) c) ↔
      ∃ S : Finset α, S.card ≤ B ∧ Constant (project F S) c := by
  constructor
  · rintro ⟨S, _, hB, hS⟩
    exact ⟨S, hB, hS⟩
  · rintro ⟨S, hB, hS⟩
    refine ⟨S, ?_, hB, hS⟩
    by_contra hn
    have he := Finset.not_nonempty_iff_eq_empty.mp hn
    apply hF
    intro a
    simpa only [he, project_empty] using hS a

private theorem portCycle_not_constant (edges : List (PortEdge ι L)) {c : Bit}
    (hF : ¬ Constant (indicator (originalClauses edges)) c) :
    ¬ Constant (indicator (portCycleFormula edges)) c := by
  rw [indicator_portCycleFormula]
  intro h
  apply hF
  intro x
  simpa only [lift_diagonal] using h (diagonal x)

/-- Budget written as in the emitter, with a nonempty certificate on each side. -/
theorem portCycle_one_threshold_iff (edges : List (PortEdge ι L))
    (hF : ¬ Constant (indicator (originalClauses edges)) 1) (k : ℕ) :
    (∃ S : Finset (CycleCopy ι L), S.Nonempty ∧
      S.card ≤ Fintype.card ι * (L + 1) - Fintype.card ι + k ∧
      Constant (project (indicator (portCycleFormula edges)) S) 1) ↔
    ∃ T : Finset ι, T.Nonempty ∧ T.card ≤ k ∧
      Constant (project (indicator (originalClauses edges)) T) 1 := by
  rw [exists_budget_nonempty_iff (portCycle_not_constant edges hF),
    portCycle_one_budget_iff, exists_budget_nonempty_iff hF]
  simp only [Nat.add_le_add_iff_left]

/-- Budget written as in the emitter, with a nonempty certificate on each side. -/
theorem portCycle_zero_threshold_iff (edges : List (PortEdge ι L))
    (hF : ¬ Constant (indicator (originalClauses edges)) 0) (k : ℕ) :
    (∃ S : Finset (CycleCopy ι L), S.Nonempty ∧ S.card ≤ (L + 1) * k ∧
      Constant (project (indicator (portCycleFormula edges)) S) 0) ↔
    ∃ T : Finset ι, T.Nonempty ∧ T.card ≤ k ∧
      Constant (project (indicator (originalClauses edges)) T) 0 := by
  rw [exists_budget_nonempty_iff (portCycle_not_constant edges hF),
    portCycle_zero_budget_iff, exists_budget_nonempty_iff hF]
  simp only [Nat.mul_le_mul_left_iff (Nat.zero_lt_succ L)]

end CopyParity.CNF


