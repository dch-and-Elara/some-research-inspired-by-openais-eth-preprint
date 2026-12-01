import FiniteCompiler
import AddressEndpoint
import ZeroAddress

namespace CNFCompiler

open Finset Crown CrownCompose

variable {I A J : Type*} [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A]

theorem addressZero_indexed (clauses : J → Finset (I × Bool))
    (index : Finset A → J) (hs : Function.Surjective index) (hn : 0 < Fintype.card I) :
    BoundedDerivative (addressZero (clauses ∘ index)) 0 (Fintype.card I) ↔
      ∃ a : I → Bool, ∀ j, ∃ i, (i,a i) ∈ clauses j := by
  rw [addressZero_iff _ hn]
  constructor
  · rintro ⟨a,ha⟩
    refine ⟨a,fun j => ?_⟩
    obtain ⟨y,rfl⟩ := hs j
    exact ha y
  · rintro ⟨a,ha⟩
    exact ⟨a,fun y => ha (index y)⟩

/-- A source evaluator only supplies its ordinary Boolean gate-trace equation.
The positive graph and its parity projection are constructed here. -/
theorem netlist_parity_contract [Fintype J] [DecidableEq J]
    (gates : Netlist J m) (out : J ⊕ Fin m) (f : Finset J → Bit)
    (hc : ∀ U : Finset J, b (Sum.elim (readBits U) (trace gates (readBits U)) out) = f U) :
    Disjoint (univ.map (netPublic gates)) (helpers (netHidden gates)) ∧
      ∀ U, Disjoint (helpers (netHidden gates)) U →
        paritySum (truth (positiveEdges (gateCNF gates out))) (helpers (netHidden gates)) U =
          f (pull (netPublic gates) U) := by
  refine ⟨netPublic_disjoint gates,fun U hu => ?_⟩
  exact (compiled_netlist_derivative gates out U hu).trans (hc _)

end CNFCompiler
