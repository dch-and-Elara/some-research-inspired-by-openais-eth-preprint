import Walk
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.Nodup

open Finset CopyParity.CNF

namespace CNFLayout

variable {V : Type*} {L : ℕ} [Fintype V]

def endpoints (ports : List (PortEdge V L)) : List (CycleCopy V L) :=
  ports.flatMap (fun e => [e.1,e.2])

private def leftOf (c : Clause (CycleCopy V L)) : CycleCopy V L := c.1.1
private def rightOf (c : Clause (CycleCopy V L)) : CycleCopy V L := c.2.1

omit [Fintype V] in
private theorem slot_map_nodup (v : V) (side : Bool) :
    ((groupCycle (L := L) v).map (if side then leftOf else rightOf)).Nodup := by
  classical
  cases side
  · simp only [Bool.false_eq_true, if_false, groupCycle, List.map_append, List.map_ofFn,
      List.map_cons, List.map_nil]
    change (List.ofFn (fun j : Fin L => (⟨v,j.succ⟩ : CycleCopy V L)) ++ [(⟨v,0⟩ : CycleCopy V L)]).Nodup
    rw [List.nodup_append]
    refine ⟨List.nodup_ofFn.mpr ?_, by simp, ?_⟩
    · intro a b h
      have he := congrArg (fun a : CycleCopy V L => a.2.val) h
      exact Fin.ext (by simp at he; omega)
    · intro a ha b hb he
      obtain ⟨j,rfl⟩ := List.mem_ofFn.mp ha
      obtain rfl := List.mem_singleton.mp hb
      have hh := congrArg (fun a : CycleCopy V L => a.2.val) he
      simp at hh
  · simp only [if_true, groupCycle, List.map_append, List.map_ofFn, List.map_cons, List.map_nil]
    change (List.ofFn (fun j : Fin L => (⟨v,j.castSucc⟩ : CycleCopy V L)) ++ [(⟨v,Fin.last L⟩ : CycleCopy V L)]).Nodup
    rw [List.nodup_append]
    refine ⟨List.nodup_ofFn.mpr ?_, by simp, ?_⟩
    · intro a b h
      exact Fin.ext (congrArg (fun a : CycleCopy V L => a.2.val) h)
    · intro a ha b hb he
      obtain ⟨j,rfl⟩ := List.mem_ofFn.mp ha
      obtain rfl := List.mem_singleton.mp hb
      have hh := congrArg (fun a : CycleCopy V L => a.2.val) he
      have hlt := j.isLt
      simp at hh
      omega

omit [Fintype V] in
private theorem slot_map_first (v : V) (side : Bool) {x : CycleCopy V L}
    (hx : x ∈ (groupCycle v).map (if side then leftOf else rightOf)) : x.1 = v := by
  obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hx
  rw [groupCycle,List.mem_append] at hc
  rcases hc with hc | hc
  · obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hc
    cases side <;> rfl
  · obtain rfl := List.mem_singleton.mp hc
    cases side <;> rfl

private theorem slot_map_all_nodup (side : Bool) :
    ((cycleClauses : Formula (CycleCopy V L)).map (if side then leftOf else rightOf)).Nodup := by
  classical
  rw [cycleClauses, List.map_flatMap, List.nodup_flatMap]
  refine ⟨fun v _ => slot_map_nodup v side, ?_⟩
  exact (Finset.nodup_toList (univ : Finset V)).imp (fun {u v} hn x hu hv =>
    hn ((slot_map_first u side hu).symm.trans (slot_map_first v side hv)))

private theorem negative_endpoint_exists (x : CycleCopy V L) :
    x ∈ ((cycleClauses : Formula (CycleCopy V L)).map leftOf) := by
  classical
  rw [cycleClauses,List.map_flatMap]
  refine List.mem_flatMap.mpr ⟨x.1, by simp, ?_⟩
  rw [groupCycle,List.map_append,List.map_ofFn,List.mem_append]
  by_cases hh : x.2.val < L
  · exact Or.inl (List.mem_ofFn.mpr ⟨⟨x.2.val,hh⟩, by cases x; rfl⟩)
  · right
    simp only [List.map_cons,List.map_nil,List.mem_singleton]
    have h : x.2 = Fin.last L := Fin.ext (by change x.2.val = L; have := x.2.isLt; omega)
    cases x with
    | mk v j =>
      change j = Fin.last L at h
      subst j
      rfl

/-- Literal lists for the two polarities of the emitted formula. -/
def polarity {α : Type*} (sign : Bool) (F : Formula α) : List α :=
  F.flatMap fun c =>
    (if c.1.2 = sign then [c.1.1] else []) ++
    (if c.2.2 = sign then [c.2.1] else [])

private theorem cycle_polarity (side : Bool) :
    polarity (!side) (cycleClauses : Formula (CycleCopy V L)) =
      cycleClauses.map (if side then leftOf else rightOf) := by
  have hs (c : Clause (CycleCopy V L)) (hc : c ∈ cycleClauses) : c.1.2 = false ∧ c.2.2 = true := by
    obtain ⟨v,_,hv⟩ := List.mem_flatMap.mp hc
    rw [groupCycle,List.mem_append] at hv
    rcases hv with hv | hv
    · obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hv
      exact ⟨rfl,rfl⟩
    · obtain rfl := List.mem_singleton.mp hv
      exact ⟨rfl,rfl⟩
  generalize h : (cycleClauses : Formula (CycleCopy V L)) = F at hs ⊢
  clear h
  induction F with
  | nil => rfl
  | cons a tail ih =>
    obtain ⟨h1,h2⟩ := hs a (by simp)
    have hs' : ∀ c ∈ tail, (c : Clause (CycleCopy V L)).1.2 = false ∧ c.2.2 = true :=
      fun c hc => hs c (List.mem_cons_of_mem _ hc)
    rw [polarity,List.flatMap_cons,List.map_cons, ← ih hs']
    cases side <;> simp [h1,h2,leftOf,rightOf,polarity]

/-- Every copy occurs negatively exactly once and positively at most twice.
The hypothesis counts occurrences, so repeated port clauses are detected. -/
theorem signed_read_three [DecidableEq V] (ports : List (PortEdge V L)) (h : (endpoints ports).Nodup)
    (x : CycleCopy V L) :
    (polarity false (portCycleFormula ports)).count x = 1 ∧
    (polarity true (portCycleFormula ports)).count x ≤ 2 := by
  have hneg : polarity false (portClauses ports) = [] := by
    simp [polarity,portClauses,positiveClause]
  have hpos : polarity true (portClauses ports) = endpoints ports := by
    simp [polarity, portClauses, positiveClause, endpoints, List.flatMap_map]
  have hp : (polarity true (cycleClauses : Formula (CycleCopy V L))).Nodup := by
    simpa using (cycle_polarity (V:=V) (L:=L) false).symm ▸ slot_map_all_nodup (V:=V) (L:=L) false
  have hcy : polarity false (cycleClauses : Formula (CycleCopy V L)) = cycleClauses.map leftOf :=
    cycle_polarity true
  have hn : (cycleClauses.map leftOf : List (CycleCopy V L)).count x = 1 := by
    apply List.nodup_iff_count_eq_one.mp
    · exact slot_map_all_nodup true
    · exact negative_endpoint_exists x
  have hle := List.nodup_iff_count_le_one.mp h x
  have hle' := List.nodup_iff_count_le_one.mp hp x
  have hadd (b : Bool) : polarity b (portCycleFormula ports) =
      polarity b (portClauses ports) ++ polarity b cycleClauses := by
    simp only [portCycleFormula, polarity, List.flatMap_append]
  constructor
  · rw [hadd, hneg, List.nil_append, hcy]
    exact hn
  · rw [hadd, List.count_append, hpos]
    omega

/-- The primal graph of the actual finite clause list is bipartite under
position parity. Since endpoints have opposite parity, it is also unit-free. -/
theorem signed_bipartite (ports : List (PortEdge V L)) (hL : (L + 1) % 2 = 0)
    (hport : ∀ e ∈ ports, e.1.2.val % 2 = 0 ∧ e.2.2.val % 2 = 1) :
    ∀ a b, ClauseEdge (portCycleFormula ports) a b → a.2.val % 2 ≠ b.2.val % 2 := by
  rintro a b ⟨c,hc,rfl,rfl⟩
  rw [portCycleFormula,List.mem_append] at hc
  rcases hc with hc | hc
  · obtain ⟨e,he,rfl⟩ := List.mem_map.mp hc
    obtain ⟨hu,hv⟩ := hport e he
    change e.1.2.val % 2 ≠ e.2.2.val % 2
    omega
  · obtain ⟨v,_,hv⟩ := List.mem_flatMap.mp hc
    rw [groupCycle,List.mem_append] at hv
    rcases hv with hv | hv
    · obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hv
      change j.val % 2 ≠ (j.val + 1) % 2
      omega
    · obtain rfl := List.mem_singleton.mp hv
      change L % 2 ≠ 0
      omega

theorem port_position_valid {s Δ j ε : ℕ} (hs : 2 ≤ s) (he : ε ≤ 1) (hj : j < Δ) :
    s * j + ε < s * Δ := by
  have h := Nat.mul_le_mul_left s (show j + 1 ≤ Δ from hj)
  rw [Nat.mul_add,Nat.mul_one] at h
  omega

theorem port_position_increasing {s j k ε δ : ℕ} (hs : 2 ≤ s) (he : ε ≤ 1) (hjk : j < k) :
    s * j + ε < s * k + δ :=
  (port_position_valid hs he hjk).trans_le (Nat.le_add_right _ _)

omit [Fintype V] in
/-- A literal edge forces a positive formula to have both 0 and 1 values. -/
theorem positive_not_constant (ports : List (PortEdge V L)) (he : ports ≠ []) :
    ¬ CopyParity.Constant (indicator (originalClauses ports)) 0 ∧
    ¬ CopyParity.Constant (indicator (originalClauses ports)) 1 := by
  classical
  have htrue : Satisfies (originalClauses ports) (fun _ => true) := by
    intro c hc
    obtain ⟨e, _, rfl⟩ := List.mem_map.mp hc
    exact Or.inl rfl
  have hfalse : ¬ Satisfies (originalClauses ports) (fun _ => false) := by
    intro h
    obtain ⟨e, es, rfl⟩ := List.exists_cons_of_ne_nil he
    have h' := h (positiveClause e.1.1 e.2.1) (by simp [originalClauses])
    simp [positiveClause, clauseHolds, litHolds] at h'
  constructor
  · intro h
    have ht := h (fun _ => true)
    simp [indicator, htrue] at ht
  · intro h
    have hf := h (fun _ => false)
    simp [indicator, hfalse] at hf

/-- The emitter's numerical size and both budgets, relative to the same
nonempty positive graph, using the actual interleaved clause order. -/
theorem emitted_budgets (ports : List (PortEdge V L)) (hports : ports ≠ [])
    (F : Formula (CycleCopy V L)) (hF : F.Perm (portCycleFormula ports)) (k : ℕ) :
    let N := Fintype.card V
    let B := L + 1
    (Fintype.card (CycleCopy V L) = N * B) ∧
    ((∃ S : Finset (CycleCopy V L), S.Nonempty ∧ S.card ≤ N * B - N + k ∧
        CopyParity.Constant (CopyParity.project (indicator F) S) 1) ↔
      ∃ T : Finset V, T.Nonempty ∧ T.card ≤ k ∧
        CopyParity.Constant (CopyParity.project (indicator (originalClauses ports)) T) 1) ∧
    ((∃ S : Finset (CycleCopy V L), S.Nonempty ∧ S.card ≤ B * k ∧
        CopyParity.Constant (CopyParity.project (indicator F) S) 0) ↔
      ∃ T : Finset V, T.Nonempty ∧ T.card ≤ k ∧
        CopyParity.Constant (CopyParity.project (indicator (originalClauses ports)) T) 0) := by
  have hi : indicator F = indicator (portCycleFormula ports) := by
    classical
    funext a
    have hs : Satisfies F a ↔ Satisfies (portCycleFormula ports) a :=
      ⟨fun h c hc => h c (hF.mem_iff.mpr hc), fun h c hc => h c (hF.mem_iff.mp hc)⟩
    simp only [indicator, hs]
  rw [hi]
  exact ⟨cycleCopy_card, portCycle_one_threshold_iff ports (positive_not_constant ports hports).2 k,
    portCycle_zero_threshold_iff ports (positive_not_constant ports hports).1 k⟩

/-- The interleaved formula has one positive clause per old edge and exactly
one implication clause per copy, including the closing implications. -/
theorem emitted_clause_count (ports : List (PortEdge V L))
    (F : Formula (CycleCopy V L)) (hF : F.Perm (portCycleFormula ports)) :
    F.length = ports.length + Fintype.card V * (L + 1) := by
  classical
  have hconst (xs : List V) :
      (xs.flatMap (groupCycle (L := L))).length = xs.length * (L + 1) := by
    induction xs with
    | nil => simp
    | cons v xs ih => simp [ih, Nat.add_mul, Nat.add_comm]
  rw [hF.length_eq]
  simp [portCycleFormula, portClauses, cycleClauses, hconst]

omit [Fintype V] in
theorem quadratic_copy_bound {N s Δ : ℕ} (hΔ : Δ ≤ N) :
    N * (s * Δ) ≤ s * N ^ 2 := by
  calc
    N * (s * Δ) ≤ N * (s * N) := Nat.mul_le_mul_left N (Nat.mul_le_mul_left s hΔ)
    _ = s * N ^ 2 := by ring

end CNFLayout
