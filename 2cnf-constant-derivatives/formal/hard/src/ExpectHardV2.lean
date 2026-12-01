import PaperMeasuredFinal
import PaperMeasuredVariants

set_option autoImplicit false
namespace WidthPaper.IndependentCNFAcceptance
open ReductionComplete ReductionComplete.Normalize Corollaries

/-- The decidable supplied path/tree requests and the budget-free exact
minimum requests, each for one solver and the original parameter bound. -/
def FourConclusions (c : ZMod 2) (P : PathInstance → Prop) : Prop :=
  ∀ (p : Program) (a : Nat → Nat) (C d : Nat), Sublinear a →
    ¬ SolvesTarget p c P a C d ∧ ¬ TreeSolver p c P a C d ∧
    ¬ MinimumSolver p c P a C d ∧ ¬ TreeMinimumSolver p c P a C d

theorem pos_zero (hnp : NPNotSubsetSUBEXP) :
    FourConclusions 0 (fun x => x.Positive ∧ x.UnitFree) :=
  by
    intro p a C d ha
    exact ⟨paper_positive_lower_bound hnp true p a C d ha, paper_positive_variants hnp true p a C d ha⟩

theorem pos_one (hnp : NPNotSubsetSUBEXP) :
    FourConclusions 1 (fun x => x.Positive ∧ x.UnitFree) :=
  by
    intro p a C d ha
    exact ⟨paper_positive_lower_bound hnp false p a C d ha, paper_positive_variants hnp false p a C d ha⟩

theorem signed_zero (hnp : NPNotSubsetSUBEXP) (g : Nat) :
    FourConclusions 0 (SignedTargetPromise g) :=
  by
    intro p a C d ha
    exact ⟨paper_signed_target_zero hnp g p a C d ha, paper_signed_variants hnp true g p a C d ha⟩

theorem signed_one (hnp : NPNotSubsetSUBEXP) (g : Nat) :
    FourConclusions 1 (SignedTargetPromise g) :=
  by
    intro p a C d ha
    exact ⟨paper_signed_target_one hnp g p a C d ha, paper_signed_variants hnp false g p a C d ha⟩

theorem minimum_none (x : PathInstance) (c : ZMod 2) :
    minimum x c = none ↔ ¬ ∃ n, CertCost x c n :=
  none_iff_no_cert x c

theorem minimum_accept (x : PathInstance) (c : ZMod 2) :
    withinBudget x.budget (minimum x c) = true ↔ x.yes c :=
  within_iff_yes x c

/-- The same fixed reduction, on any source word, writes the actual
decomposition, within a polynomial of the ORIGINAL source word length.
No promised SAT3 strings, gate tables, compact banks or cost witnesses
are hypotheses of the conclusion. -/
theorem positive_source (z : Bool) (L : Word → Prop) (np : NP L) :
    ∃ (sat : Word → SAT3) (q : Program) (d W : Nat), 0 < W ∧
      q.Computes (fun w => (totalInstance (sat w).word z false 0).word)
        (fun w => (w.length + 2)^d) ∧
      ∀ w, let x := totalInstance (sat w).word z false 0
        x.ValidPath ∧ x.Positive ∧ x.UnitFree ∧
        x.width ≤ W*Nat.log 2 (w.length+2) ∧ (x.yes (if z then 0 else 1) ↔ L w) :=
  paper_positive_sourceWidth z L np

theorem signed_source (g : Nat) (z : Bool) (L : Word → Prop) (np : NP L) :
    ∃ (sat : Word → SAT3) (q : Program) (d W : Nat), 0 < W ∧
      q.Computes (fun w => (totalInstance (sat w).word z true g).word)
        (fun w => (w.length + 2)^d) ∧
      ∀ w, let x := totalInstance (sat w).word z true g
        x.ValidPath ∧ SignedTargetPromise g x ∧
        x.width ≤ W*Nat.log 2 (w.length+2) ∧ (x.yes (if z then 0 else 1) ↔ L w) :=
  paper_signed_sourceWidth g z L np

#print axioms pos_zero
#print axioms pos_one
#print axioms signed_zero
#print axioms signed_one
#print axioms minimum_none
#print axioms minimum_accept
#print axioms positive_source
#print axioms signed_source
end WidthPaper.IndependentCNFAcceptance
