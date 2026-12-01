import CompilerBags
import PortProperties

open Finset CopyParity CopyParity.CNF
open scoped BigOperators

namespace CNFLayout

/-- The sorted, deduplicated layout lists the same unordered graph as the
compiler's directed endpoint pairs. No restriction on multiplicities. -/
def PortEdgesAgree {V : Type*} {L : ℕ}
    (E : Finset (V × V)) (ports : List (PortEdge V L)) : Prop :=
  (∀ e ∈ ports, (e.1.1,e.2.1) ∈ E ∨ (e.2.1,e.1.1) ∈ E) ∧
  (∀ u v, (u,v) ∈ E → ∃ e ∈ ports,
    (e.1.1 = u ∧ e.2.1 = v) ∨ (e.2.1 = u ∧ e.1.1 = v))

theorem original_truth {V : Type*} [Fintype V] {L : ℕ}
    (E : Finset (V × V)) (ports : List (PortEdge V L)) (h : PortEdgesAgree E ports)
    (a : Cube V) :
    indicator (originalClauses ports) a = Crown.truth E (CNFCompiler.trueSet a) := by
  classical
  have hs : Satisfies (originalClauses ports) a ↔ Crown.Satisfies E (CNFCompiler.trueSet a) := by
    constructor
    · intro hf p hp
      obtain ⟨e, he, hdir⟩ := h.2 p.1 p.2 hp
      have ht := hf (positiveClause e.1.1 e.2.1) (List.mem_map.mpr ⟨e, he, rfl⟩)
      change a e.1.1 = true ∨ a e.2.1 = true at ht
      simp only [CNFCompiler.mem_trueSet]
      rcases hdir with ⟨hu,hv⟩ | ⟨hu,hv⟩
      · simpa only [hu,hv] using ht
      · simpa only [hu,hv,or_comm] using ht
    · intro hs c hc
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hc
      change a e.1.1 = true ∨ a e.2.1 = true
      rcases h.1 e he with hleft | hright
      · simpa only [CNFCompiler.mem_trueSet] using hs _ hleft
      · simpa only [CNFCompiler.mem_trueSet,or_comm] using hs _ hright
  simp only [indicator, Crown.truth, Crown.bit, hs]

theorem old_cover_after_orientation {V I : Type*} [LinearOrder I] {L : ℕ}
    {E : Finset (V × V)} {ports : List (PortEdge V L)} {bags : I → Finset V}
    (h : PortEdgesAgree E ports) (cover : TwoCNFWidth.Covers (fun u v => (u,v) ∈ E) bags) :
    TwoCNFWidth.Covers (ClauseEdge (originalClauses ports)) bags := by
  refine ⟨cover.vertex, ?_, cover.interval⟩
  rintro u v ⟨c,hc,rfl,rfl⟩
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp hc
  rcases h.1 e he with hu | hv
  · exact cover.edge _ _ hu
  · obtain ⟨i,hi,hj⟩ := cover.edge _ _ hv
    exact ⟨i,hj,hi⟩

/-- The two APIs sum over exactly the same completions of the exterior.
The selected true-set is the bijection's target. -/
theorem original_project_eq {V : Type*} [Fintype V] [DecidableEq V] {L : ℕ}
    (E : Finset (V × V)) (ports : List (PortEdge V L)) (h : PortEdgesAgree E ports)
    (S : Finset V) (b : Cube V) :
    project (indicator (originalClauses ports)) S b =
      Crown.paritySum (Crown.truth E) S (CNFCompiler.trueSet b \ S) := by
  classical
  letI : Fintype (Cube V) :=
    @Pi.instFintype V (fun _ => Bool) (Classical.decEq V) ‹Fintype V› (fun _ => Bool.fintype)
  have hsplit (a : Cube V) (ha : AgreesOutside S a b) :
      CNFCompiler.trueSet a = (CNFCompiler.trueSet b \ S) ∪ (CNFCompiler.trueSet a ∩ S) := by
    ext v
    by_cases hv : v ∈ S
    · simp [hv]
    · simp [hv, ha v hv]
  have trueSet_inj : Function.Injective (CNFCompiler.trueSet (A := V)) := by
    intro a c he
    funext v
    have hp : a v = true ↔ c v = true := by
      simp only [← CNFCompiler.mem_trueSet, he]
    cases h₁ : a v <;> cases h₂ : c v <;> simp_all
  unfold project Crown.paritySum
  rw [← sum_filter]
  refine sum_bij (fun a _ => CNFCompiler.trueSet a ∩ S) ?_ ?_ ?_ ?_
  · intro a _
    exact mem_powerset.mpr inter_subset_right
  · intro a ha c hc hac
    change CNFCompiler.trueSet a ∩ S = CNFCompiler.trueSet c ∩ S at hac
    apply trueSet_inj
    calc
      CNFCompiler.trueSet a = _ := hsplit a (mem_filter.mp ha).2
      _ = _ := by rw [hac]
      _ = CNFCompiler.trueSet c := (hsplit c (mem_filter.mp hc).2).symm
  · intro T hT
    let a : Cube V := fun i => decide (i ∈ (CNFCompiler.trueSet b \ S) ∪ T)
    have ha : AgreesOutside S a b := by
      intro v hv
      have hT' : v ∉ T := fun h' => hv (mem_powerset.mp hT h')
      cases hb : b v <;> simp [a, hv, hT', hb]
    refine ⟨a, mem_filter.mpr ⟨mem_univ _, ha⟩, ?_⟩
    have ht : CNFCompiler.trueSet a = (CNFCompiler.trueSet b \ S) ∪ T := by
      ext v
      simp [a]
    change CNFCompiler.trueSet a ∩ S = T
    rw [ht]
    ext v
    by_cases hv : v ∈ S
    · simp [hv]
    · have hT' : v ∉ T := fun h' => hv (mem_powerset.mp hT h')
      simp [hv, hT']
  · intro a ha
    rw [original_truth E ports h a]
    exact congrArg (Crown.truth E) (hsplit a (mem_filter.mp ha).2)

theorem original_bounded_derivative {V : Type*} [Fintype V] [DecidableEq V] {L : ℕ}
    (E : Finset (V × V)) (ports : List (PortEdge V L)) (h : PortEdgesAgree E ports)
    (k : ℕ) (target : Bit) :
    (∃ S : Finset V, S.Nonempty ∧ S.card ≤ k ∧
        Constant (project (indicator (originalClauses ports)) S) target) ↔
      Crown.BoundedDerivative (Crown.truth E) target k := by
  classical
  constructor
  · rintro ⟨S,hS,hk,hc⟩
    refine ⟨S,hS,?_,hk⟩
    intro U hU
    let b : Cube V := fun v => decide (v ∈ U)
    have hb : CNFCompiler.trueSet b \ S = U := by
      ext v
      simp only [mem_sdiff, CNFCompiler.mem_trueSet, b, decide_eq_true_eq]
      exact ⟨And.left, fun hv => ⟨hv, fun hs => disjoint_left.mp hU hs hv⟩⟩
    have hp := hc b
    rw [original_project_eq E ports h, hb] at hp
    exact hp
  · rintro ⟨S,hS,hc,hk⟩
    refine ⟨S,hS,hk,?_⟩
    intro b
    rw [original_project_eq E ports h]
    exact hc _ (disjoint_left.mpr (fun _ hx hy => (mem_sdiff.mp hy).2 hx))

/-- The two emitted budgets agree with Russell's actual positive-graph BCD API.
Only the identification of the unordered edge list and its interleaving are needed. -/
theorem emitted_crown_budgets {V : Type*} [Fintype V] [DecidableEq V] {L : ℕ}
    (E : Finset (V × V)) (ports : List (PortEdge V L)) (h : PortEdgesAgree E ports)
    (hports : ports ≠ []) (F : Formula (CycleCopy V L))
    (hF : F.Perm (portCycleFormula ports)) (k : ℕ) :
    ((∃ S : Finset (CycleCopy V L), S.Nonempty ∧
        S.card ≤ Fintype.card V * (L + 1) - Fintype.card V + k ∧
        Constant (project (indicator F) S) 1) ↔ Crown.BoundedDerivative (Crown.truth E) 1 k) ∧
    ((∃ S : Finset (CycleCopy V L), S.Nonempty ∧ S.card ≤ (L + 1) * k ∧
        Constant (project (indicator F) S) 0) ↔ Crown.BoundedDerivative (Crown.truth E) 0 k) := by
  obtain ⟨_, hone, hzero⟩ := emitted_budgets ports hports F hF k
  exact ⟨hone.trans (original_bounded_derivative E ports h k 1),
    hzero.trans (original_bounded_derivative E ports h k 0)⟩

end CNFLayout
