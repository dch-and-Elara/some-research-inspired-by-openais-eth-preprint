import Public
set_option autoImplicit false
namespace WidthPaper.IndependentCNFReadTwo
open WidthPaper.ReadTwo
/-- A single ordinary program; no decomposition is supplied. This predicate
quantifies even over malformed raw input strings. -/
def RawDecision (c : ZMod 2) : Prop :=
  ∃ p : Program, ∀ w : Word, ∃ b : Bool,
    (b = true ↔ RawReadTwoLanguage c w) ∧
    ∃ t ≤ 608269662000000138310401*(w.length+2)^3, p.Runs w t [b]

theorem zero : RawDecision 0 := by
  refine ⟨ReadTwo.Complete.PhysicalScheduler.solver false, ?_⟩
  intro w
  exact ReadTwo.Complete.Acceptance.decision false w

theorem one : RawDecision 1 := by
  refine ⟨ReadTwo.Complete.PhysicalScheduler.solver true, ?_⟩
  intro w
  exact ReadTwo.Complete.Acceptance.decision true w

#print axioms zero
#print axioms one
end WidthPaper.IndependentCNFReadTwo
