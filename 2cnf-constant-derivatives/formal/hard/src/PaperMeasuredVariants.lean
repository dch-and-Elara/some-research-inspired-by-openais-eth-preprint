import MeasuredWidthVariants
import PaperMeasuredFinal
set_option autoImplicit false
namespace WidthPaper.Corollaries
open ReductionComplete.Normalize

/-- Both values for the derivative on positive, unit-free 2CNF, supplied tree
decision, minimum certificate given a supplied path, and minimum given a
supplied tree. No auxiliary physical producer is a hypothesis. -/
theorem paper_positive_variants (hnp : NPNotSubsetSUBEXP) (z : Bool)
    (p : Program) (a : Nat → Nat) (C d : Nat) (ha : Sublinear a) :
    let c : ZMod 2 := if z then 0 else 1
    let P := fun x : PathInstance => x.Positive ∧ x.UnitFree
    ¬ TreeSolver p c P a C d ∧ ¬ MinimumSolver p c P a C d ∧ ¬ TreeMinimumSolver p c P a C d :=
  positive_variants FinalHard.RawTableau.rawNP_canonicalSATFieldHard hnp z p a C d ha

/-- Same three actual decision/optimization formulations on signed read-three
bipartite unit-free instances at arbitrarily prescribed fixed girth, for both
target bits, no assumed front end nor assumed bag machine. -/
theorem paper_signed_variants (hnp : NPNotSubsetSUBEXP) (z : Bool) (g : Nat)
    (p : Program) (a : Nat → Nat) (C d : Nat) (ha : Sublinear a) :
    let c : ZMod 2 := if z then 0 else 1
    let P := SignedTargetPromise g
    ¬ TreeSolver p c P a C d ∧ ¬ MinimumSolver p c P a C d ∧ ¬ TreeMinimumSolver p c P a C d :=
  signed_variants FinalHard.RawTableau.rawNP_canonicalSATFieldHard hnp z g
    (canonicalSigned_concrete z g) p a C d ha

#print axioms paper_positive_variants
#print axioms paper_signed_variants
end WidthPaper.Corollaries