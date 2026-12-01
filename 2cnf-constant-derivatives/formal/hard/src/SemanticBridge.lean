import PaperGrowth
import PortProperties
import AddressEndpoint
import ClauseTransfer
import FiniteCompiler

namespace WidthPaper

open CopyParity CopyParity.CNF
open scoped BigOperators

/-- Clause and bag lists for the same numbering used by the binary encoding. -/
def formulaInstance {V : Type} {n : Nat} (number : V ≃ Fin n)
    (F : Formula V) (K : Nat) (bags : List (List V)) : PathInstance :=
  ⟨n, F.map (fun c => (⟨number c.1.1, c.1.2⟩, ⟨number c.2.1, c.2.2⟩)),
    K, bags.map (List.map number)⟩

theorem formulaInstance_eval {V : Type} {n : Nat} (number : V ≃ Fin n)
    (F : Formula V) (K : Nat) (bags : List (List V)) (a : Fin n → Bool) :
    (formulaInstance number F K bags).eval a = true ↔ Satisfies F (a ∘ number) := by
  simp only [formulaInstance, PathInstance.eval, List.all_eq_true, List.forall_mem_map,
    Satisfies]
  simp [Literal.eval, clauseHolds, litHolds]

def FormulaYes {V : Type} [Fintype V] (F : Formula V) (K : Nat) (target : Bit) : Prop :=
  ∃ S : Finset V, S.Nonempty ∧ S.card ≤ K ∧ Constant (project (indicator F) S) target

private theorem reindexed_derivative {V : Type} [Fintype V] {n : Nat}
    (e : V ≃ Fin n) (F : Formula V) (K : Nat) (B : List (List V))
    (S : Finset V) (a : Fin n → Bool) :
    (formulaInstance e F K B).derivative (S.map e.toEmbedding) a =
      project (indicator F) S (a ∘ e) := by
  classical
  unfold PathInstance.derivative project
  apply Fintype.sum_equiv (e.symm.arrowCongr (Equiv.refl Bool))
  intro b
  have hb : (∀ i ∉ S.map e.toEmbedding, b i = a i) ↔
      AgreesOutside S (b ∘ e) (a ∘ e) := by
    constructor
    · intro h v hv
      exact h (e v) (by simpa using hv)
    · intro h i hi
      simpa using h (e.symm i) (by simpa [Finset.mem_map_equiv] using hi)
  have he : (e.symm.arrowCongr (Equiv.refl Bool)) b = b ∘ e := rfl
  simp only [formulaInstance_eval, he]
  by_cases h : ∀ i : Fin (formulaInstance e F K B).n, i ∉ S.map e.toEmbedding → b i = a i
  · have hc := hb.mp h
    by_cases hs : Satisfies F (b ∘ e)
    · rw [if_pos ⟨h,hs⟩, if_pos hc, indicator, if_pos hs]
    · rw [if_neg (fun hp => hs hp.2), if_pos hc, indicator, if_neg hs]
  · have hc : ¬ AgreesOutside S (b ∘ e) (a ∘ e) := fun hp => h (hb.mpr hp)
    rw [if_neg (fun hp => h hp.1), if_neg hc]

/-- Actual binary-instance semantics, invariant under numbering and the
choice of the supplied bags. -/
theorem formulaInstance_yes {V : Type} [Fintype V] {n : Nat}
    (e : V ≃ Fin n) (F : Formula V) (K : Nat) (B : List (List V)) (target : Bit) :
    (formulaInstance e F K B).yes target ↔ FormulaYes F K target := by
  classical
  constructor
  · rintro ⟨S,hS,hK,h⟩
    let T := S.map e.symm.toEmbedding
    have hTS : T.map e.toEmbedding = S := by ext i; simp [T, Finset.mem_map_equiv]
    refine ⟨T, by simpa [T] using hS, by simpa [T] using hK, ?_⟩
    intro a
    have ha := reindexed_derivative e F K B T (a ∘ e.symm)
    rw [hTS, h] at ha
    simpa [Function.comp_def] using ha.symm
  · rintro ⟨S,hS,hK,h⟩
    refine ⟨S.map e.toEmbedding, by simpa using hS, by simpa using hK, ?_⟩
    intro a
    rw [reindexed_derivative]
    exact h _

private theorem original_not_constant {V : Type} [Fintype V] {L : Nat}
    (ports : List (PortEdge V L)) (hports : ports ≠ []) (c : Bit)
    (hc : c = 0 ∨ c = 1) :
    ¬ Constant (indicator (originalClauses ports)) c := by
  classical
  cases ports with
  | nil => exact False.elim (hports rfl)
  | cons e es =>
    intro h
    rcases hc with rfl | rfl
    · have htrue : Satisfies (originalClauses (e :: es)) (fun _ => true) := by
        simp [originalClauses, Satisfies, positiveClause, clauseHolds, litHolds]
      exact (one_ne_zero : (1 : Bit) ≠ 0) (by simpa [indicator, htrue] using h (fun _ => true))
    · have hfalse : ¬ Satisfies (originalClauses (e :: es)) (fun _ => false) := by
        intro hf
        have hf' := hf (positiveClause e.1.1 e.2.1) (by simp [originalClauses])
        simp [positiveClause, clauseHolds, litHolds] at hf'
      exact (zero_ne_one : (0 : Bit) ≠ 1) (by simpa [indicator, hfalse] using h (fun _ => false))

/-- The actual signed clause list, with the two target-dependent budgets. -/
noncomputable def signedInstance {V : Type} [Fintype V] {L n : Nat}
    (e : CycleCopy V L ≃ Fin n) (ports : List (PortEdge V L))
    (bags : List (List (CycleCopy V L))) (K : Nat) (zero : Bool) : PathInstance :=
  formulaInstance e (portCycleFormula ports)
    (if zero then (L+1)*K else Fintype.card V*(L+1)-Fintype.card V+K) bags

theorem signedInstance_one_iff {V : Type} [Fintype V] {L n : Nat}
    (e : CycleCopy V L ≃ Fin n) (ports : List (PortEdge V L)) (hports : ports ≠ [])
    (bags : List (List (CycleCopy V L))) (K : Nat) :
    (signedInstance e ports bags K false).yes 1 ↔ FormulaYes (originalClauses ports) K 1 := by
  unfold signedInstance
  rw [formulaInstance_yes]
  exact portCycle_one_threshold_iff ports (original_not_constant ports hports 1 (Or.inr rfl)) K

theorem signedInstance_zero_iff {V : Type} [Fintype V] {L n : Nat}
    (e : CycleCopy V L ≃ Fin n) (ports : List (PortEdge V L)) (hports : ports ≠ [])
    (bags : List (List (CycleCopy V L))) (K : Nat) :
    (signedInstance e ports bags K true).yes 0 ↔ FormulaYes (originalClauses ports) K 0 := by
  unfold signedInstance
  rw [formulaInstance_yes]
  exact portCycle_zero_threshold_iff ports (original_not_constant ports hports 0 (Or.inl rfl)) K


/-- The list of bags in a signed input is the actual interval walk. -/
noncomputable def walkBags {V : Type} {L T : Nat} [Fintype V]
    (walk : CNFLayout.Walk V L T) : List (List (CycleCopy V L)) :=
  List.ofFn (fun t => (CNFLayout.copyBags walk t).toList)

theorem formulaInstance_validPath {V : Type} {n T : Nat}
    (e : V ≃ Fin n) (F : Formula V) (K : Nat) (bags : Fin T → Finset V)
    (cover : TwoCNFWidth.Covers (CNFLayout.ClauseEdge F) bags) :
    (formulaInstance e F K (List.ofFn (fun i => (bags i).toList))).ValidPath := by
  classical
  let x := formulaInstance e F K (List.ofFn (fun i => (bags i).toList))
  have hlen : x.bags.length = T := by simp [x, formulaInstance]
  let ix : Fin x.bags.length ≃ Fin T := finCongr hlen
  have hget (i : Fin x.bags.length) (v : V) :
      e v ∈ x.bags.get i ↔ v ∈ bags (ix i) := by
    simp [x, formulaInstance, List.get_eq_getElem, ix, finCongr, List.mem_map]
    rfl
  change x.ValidPath
  constructor
  · intro v
    obtain ⟨i,hi⟩ := cover.vertex (e.symm v)
    refine ⟨ix.symm i, ?_⟩
    simpa using (hget (ix.symm i) (e.symm v)).mpr (by simpa using hi)
  constructor
  · intro c hc
    obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hc
    obtain ⟨i,hi,hj⟩ := cover.edge d.1.1 d.2.1 ⟨d,hd,rfl,rfl⟩
    exact ⟨ix.symm i, (hget _ _).mpr (by simpa using hi), (hget _ _).mpr (by simpa using hj)⟩
  · intro v i j k hij hjk hi hk
    let u := e.symm v
    have he : e u = v := e.apply_symm_apply v
    rw [← he] at hi hk ⊢
    apply (hget j u).mpr
    apply cover.interval u (ix i) (ix j) (ix k)
    · exact hij
    · exact hjk
    · exact (hget i u).mp hi
    · exact (hget k u).mp hk

theorem signedInstance_validPath {V : Type} [Fintype V] {L n T : Nat}
    (e : CycleCopy V L ≃ Fin n) (ports : List (PortEdge V L))
    (walk : CNFLayout.Walk V L T) (K : Nat) (zero : Bool)
    (hports : ∀ p ∈ ports, ∃ t, CNFLayout.Alive walk t p.1 ∧ CNFLayout.Alive walk t p.2) :
    (signedInstance e ports (walkBags walk) K zero).ValidPath := by
  unfold signedInstance walkBags
  exact formulaInstance_validPath _ _ _ _ (CNFLayout.port_path walk ports hports)


theorem project_truthSet {V : Type} [Fintype V] [DecidableEq V]
    (f : Finset V → Bit) (S U : Finset V) (hU : Disjoint S U) :
    project (fun a => f (CNFCompiler.trueSet a)) S (CNFCompiler.readBits U) =
      Crown.paritySum f S U := by
  classical
  unfold project Crown.paritySum
  rw [← Finset.sum_filter]
  have hout (a : Cube V) (ha : AgreesOutside S a (CNFCompiler.readBits U)) :
      U ∪ (CNFCompiler.trueSet a ∩ S) = CNFCompiler.trueSet a := by
    ext v
    by_cases hv : v ∈ S
    · have hv' : v ∉ U := fun hu => Finset.disjoint_left.mp hU hv hu
      simp [hv,hv']
    · have htest := ha v hv
      simp [CNFCompiler.readBits] at htest
      simp [CNFCompiler.mem_trueSet, hv, htest]
  refine Finset.sum_bij (fun a _ => CNFCompiler.trueSet a ∩ S) ?_ ?_ ?_ ?_
  · intro a _
    exact Finset.mem_powerset.mpr Finset.inter_subset_right
  · intro a ha b hb h
    have hsa := hout a (Finset.mem_filter.mp ha).2
    have hsb := hout b (Finset.mem_filter.mp hb).2
    change CNFCompiler.trueSet a ∩ S = CNFCompiler.trueSet b ∩ S at h
    have ht : CNFCompiler.trueSet a = CNFCompiler.trueSet b := by rw [← hsa, h, hsb]
    simpa using congrArg CNFCompiler.readBits ht
  · intro T hT
    have hsub := Finset.mem_powerset.mp hT
    refine ⟨CNFCompiler.readBits (U ∪ T), ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      intro i hi
      have hn : i ∉ T := fun hm => hi (hsub hm)
      simp [CNFCompiler.readBits,hn]
    · ext i
      by_cases hi : i ∈ S
      · have hn : i ∉ U := fun hu => Finset.disjoint_left.mp hU hi hu
        simp [hi,hn]
      · have hn : i ∉ T := fun ht => hi (hsub ht)
        simp [hi,hn]
  · intro a ha
    rw [hout a (Finset.mem_filter.mp ha).2]

theorem original_formula_yes {V : Type} [Fintype V] [DecidableEq V] {L : Nat}
    (E : Finset (V × V)) (ports : List (PortEdge V L))
    (he : CNFLayout.PortEdgesAgree E ports) (K : Nat) (c : Bit) :
    FormulaYes (originalClauses ports) K c ↔ Crown.BoundedDerivative (Crown.truth E) c K := by
  classical
  have hind : indicator (originalClauses ports) = fun a => Crown.truth E (CNFCompiler.trueSet a) :=
    funext (CNFLayout.original_truth E ports he)
  unfold FormulaYes Crown.BoundedDerivative
  rw [hind]
  constructor
  · rintro ⟨S,hS,hK,h⟩
    exact ⟨S,hS,fun U hU => (project_truthSet _ _ _ hU).symm.trans (h _),hK⟩
  · rintro ⟨S,hS,h,hK⟩
    refine ⟨S,hS,hK,fun a => ?_⟩
    let U := CNFCompiler.trueSet a \ S
    have hU : Disjoint S U := Finset.sdiff_disjoint.symm
    have hout : AgreesOutside S a (CNFCompiler.readBits U) := by
      intro i hi
      cases ha : a i <;> simp [U,CNFCompiler.readBits,CNFCompiler.mem_trueSet,hi,ha]
    rw [project_congr_outside _ _ hout, project_truthSet _ _ _ hU]
    exact h _ hU

/-- The signed binary instance and the compiler's actual positive graph
have the same answer, including a nonempty support on both sides. -/
theorem signedInstance_compilerGraph_iff {V : Type} [Fintype V] [DecidableEq V] {L n : Nat}
    (E : Finset (V × V)) (e : CycleCopy V L ≃ Fin n)
    (ports : List (PortEdge V L)) (hports : ports ≠ []) (he : CNFLayout.PortEdgesAgree E ports)
    (bags : List (List (CycleCopy V L))) (K : Nat) (zero : Bool) :
    let c : Bit := if zero then 0 else 1
    (signedInstance e ports bags K zero).yes c ↔ Crown.BoundedDerivative (Crown.truth E) c K := by
  cases zero
  · exact (signedInstance_one_iff e ports hports bags K).trans (original_formula_yes E ports he K 1)
  · exact (signedInstance_zero_iff e ports hports bags K).trans (original_formula_yes E ports he K 0)

end WidthPaper
