import SemanticBridge
import ReductionBoundary

namespace WidthPaper

open CopyParity CopyParity.CNF

def SAT3.clauseSet (s : SAT3) (i : Fin s.clauses.length) : Finset (Fin s.n × Bool) :=
  ((s.clauses.get i).map fun l => (l.index, l.sign)).toFinset

theorem SAT3.yes_iff_clauseSet (s : SAT3) :
    s.yes ↔ ∃ a : Fin s.n → Bool, ∀ j, ∃ i, (i,a i) ∈ s.clauseSet j := by
  have hl (a : Fin s.n → Bool) (c : List (Literal s.n)) :
      (∃ l ∈ c, l.eval a = true) ↔
        ∃ i, (i,a i) ∈ (c.map fun l => (l.index,l.sign)).toFinset := by
    simp only [List.mem_toFinset, List.mem_map, Literal.eval, beq_iff_eq, Prod.mk.injEq]
    constructor
    · rintro ⟨l, hl, he⟩
      exact ⟨l.index,l,hl,rfl,he.symm⟩
    · rintro ⟨i,l,hl,rfl,he⟩
      exact ⟨l,hl,he.symm⟩
  unfold SAT3.yes
  constructor
  · rintro ⟨a,h⟩
    exact ⟨a,fun j => (hl a _).mp (h _ (List.get_mem _ _))⟩
  · rintro ⟨a,h⟩
    refine ⟨a,fun c hc => ?_⟩
    obtain ⟨j,rfl⟩ := List.mem_iff_get.mp hc
    exact (hl a _).mpr (h j)

theorem addressed_one_iff_sat {A : Type} [Fintype A] [DecidableEq A]
    (s : SAT3) (hn : 0 < s.n) (index : Finset A → Fin s.clauses.length)
    (hindex : Function.Surjective index) :
    Crown.BoundedDerivative (ClauseAddress.gadget (s.clauseSet ∘ index)) 1 s.n ↔ s.yes := by
  rw [s.yes_iff_clauseSet]
  simpa only [Fintype.card_fin] using
    (CrownCompose.addressed_bcd_iff s.clauseSet index hindex (by simpa using hn))

theorem addressed_zero_iff_sat {A : Type} [Fintype A] [DecidableEq A]
    (s : SAT3) (hn : 0 < s.n) (index : Finset A → Fin s.clauses.length)
    (hindex : Function.Surjective index) :
    Crown.BoundedDerivative (CNFCompiler.addressZero (s.clauseSet ∘ index)) 0 s.n ↔ s.yes := by
  rw [s.yes_iff_clauseSet]
  simpa only [Fintype.card_fin] using
    (CNFCompiler.addressZero_indexed s.clauseSet index hindex (by simpa using hn))

/-- Transfer to the encoded signed input even when clause events are interleaved. -/
theorem emitted_compilerGraph_iff {V : Type} [Fintype V] [DecidableEq V] {L n : Nat}
    (E : Finset (V × V)) (e : CycleCopy V L ≃ Fin n)
    (ports : List (PortEdge V L)) (hports : ports ≠ []) (he : CNFLayout.PortEdgesAgree E ports)
    (F : Formula (CycleCopy V L)) (hF : F.Perm (portCycleFormula ports))
    (bags : List (List (CycleCopy V L))) (K : Nat) (zero : Bool) :
    let c : Bit := if zero then 0 else 1
    let B := if zero then (L+1)*K else Fintype.card V*(L+1)-Fintype.card V+K
    (formulaInstance e F B bags).yes c ↔ Crown.BoundedDerivative (Crown.truth E) c K := by
  have h := CNFLayout.emitted_crown_budgets E ports he hports F hF K
  cases zero <;> dsimp only
  · rw [formulaInstance_yes]
    exact h.1
  · rw [formulaInstance_yes]
    exact h.2


/-- The actual compressed one-target formula in the signed binary instance.
The remaining source-side premise is the first stage's pointwise projection. -/
theorem emitted_addressed_one_iff_sat
    {A β : Type} [Fintype A] [DecidableEq A] [Fintype β] [DecidableEq β]
    {m L n : Nat} (s : SAT3) (hn : 0 < s.n)
    (index : Finset A → Fin s.clauses.length) (hindex : Function.Surjective index)
    (hclause : ∃ j, (s.clauseSet j).Nonempty)
    (first : CrownCompose.Stage (CrownCompose.InnerOld m β) (Fin m))
    (hfirst : first.helper = CrownCompose.innerHelper)
    (pub : ((Fin s.n × Bool) ⊕ A) ↪ CrownCompose.InnerOld m β)
    (hproj : first.Projects pub (ClauseAddress.gadget (s.clauseSet ∘ index)))
    (hk : first.cost + s.n < first.guardSize)
    (number : CycleCopy (CrownCompose.OuterOld m β ⊕ CrownCompose.Slots m) L ≃ Fin n)
    (ports : List (PortEdge (CrownCompose.OuterOld m β ⊕ CrownCompose.Slots m) L))
    (hports : ports ≠ [])
    (he : CNFLayout.PortEdgesAgree (CrownCompose.outerStage first.base first.distinct).formula ports)
    (F : Formula (CycleCopy (CrownCompose.OuterOld m β ⊕ CrownCompose.Slots m) L))
    (hF : F.Perm (portCycleFormula ports))
    (bags : List (List (CycleCopy (CrownCompose.OuterOld m β ⊕ CrownCompose.Slots m) L))) :
    let K := (CrownCompose.outerStage first.base first.distinct).cost + (first.cost + s.n)
    let N := Fintype.card (CrownCompose.OuterOld m β ⊕ CrownCompose.Slots m)
    (formulaInstance number F (N * (L+1) - N + K) bags).yes 1 ↔ s.yes := by
  let K := (CrownCompose.outerStage first.base first.distinct).cost + (first.cost + s.n)
  have h := emitted_compilerGraph_iff _ number ports hports he F hF bags K false
  apply h.trans
  rw [s.yes_iff_clauseSet]
  simpa only [CrownCompose.Stage.output, Fintype.card_fin] using
    (CrownCompose.addressed_actual_two_crowns_iff s.clauseSet index hindex
      (by simpa using hn) hclause first hfirst pub hproj (by simpa using hk))

end WidthPaper
