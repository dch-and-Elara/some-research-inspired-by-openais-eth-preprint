import CanonicalMeasuredWidth
import ScheduleCanonicalCase
import SmallSignedWord
import ScheduleLayoutSerialize

set_option autoImplicit false

namespace WidthPaper.ReductionComplete.Normalize

open Emitter SignedLift CNFTrace
open WidthPaper.FinalTail WidthPaper.ReadTwo

open private WidthPaper.ReductionComplete.Normalize.live_of_case
  WidthPaper.ReductionComplete.Normalize.fixed_of_case from ScheduleCanonicalPositive

/-- The desired (ordered) output on a checked positive layout: this uses
the same lift as the compilation specification, not a different isomorphic graph. -/
theorem dispatch_lift_eq_total (s : SAT3) (z : Bool) (g : Nat) (old : PathInstance)
    (check : checkedEmitter (CanonicalTrace.prune s) z false = some old)
    (p : old.ValidPath) (u : old.UnitFree) (hne : old.clauses ≠ []) :
    totalInstance s.word z true g = liftNumbered old p u hne g z := by
  have parsed : readSAT3 s.word = some (s,[]) := by
    simpa only [List.append_nil] using readSAT3_encoded s []
  have si := SignedWord.signed_instance_exact parsed z check hne g
  rw [SignedWord.instanceOf_encoded] at si
  have ci : canonicalInstance s.word z true g = some (liftNumbered old p u hne g z) := by
    simpa only [canonicalInstance,readCanonical_encoded,Option.bind_some] using si
  simp only [totalInstance,ci,Option.getD_some]

private theorem dispatch_fixed_eq (s : SAT3) (z : Bool) (g : Nat) (ans : Bool)
    (e : specificationCase s = (if ans then .triviallyYes else .emptyClause)) :
    totalInstance s.word z true g = SignedWord.fixedSigned g z ans := by
  obtain ⟨old,check,_,_,_,_,_,_⟩ := positive_checked_all s z
  have oldEq : old = fixedInstance z ans :=
    Option.some.inj ((checked_positive_functional check).symm.trans
      (functional_from_fixed (WidthPaper.ReductionComplete.Normalize.fixed_of_case s z ans e)))
  subst old
  have ne : (fixedInstance z ans).clauses ≠ [] := by cases z <;> cases ans <;> decide
  exact dispatch_lift_eq_total s z g _ check (fixed_path z ans) (fixed_structure z ans).2.1 ne

/-- Runtime bound on all canonical input words. Fixed words depend on the target bit
and the fixed girth, not on the SAT input. The address classifier, branch writes and
source copy are charged even when the live pipeline is not invoked. -/
def signedDispatchCost (g : Nat) (z : Bool) (liveCost : Nat → Nat) (L : Nat) : Nat :=
  6*L+2+(4*addressRowsCost L+13)+(liveCost L+
    2*max (SignedWord.fixedSigned g z true).word.length (SignedWord.fixedSigned g z false).word.length+5)

theorem signedDispatchCost_poly (g : Nat) (z : Bool) {h : Nat → Nat} (hp : StepPolynomial h) :
    StepPolynomial (signedDispatchCost g z h) := by
  let c := StepPolynomial.constant
  exact ((((c 6).mul StepPolynomial.identity).add (c 2)).add
    (((c 4).mul addressRowsCost_poly).add (c 13))).add
    ((hp.add (c (2*max (SignedWord.fixedSigned g z true).word.length
      (SignedWord.fixedSigned g z false).word.length))).add (c 5))

def signedDispatchMachine (z : Bool) (g : Nat) (main : Machine) : Machine :=
  (canonicalCaseBlock main (SignedWord.fixedSigned g z true).word (SignedWord.fixedSigned g z false).word).machine

/-- Only live canonical inputs need the signed producer. The other two branches are
physically executed by the existing classifier and fixed writers. -/
theorem signedDispatchMachine_runs (z : Bool) (g : Nat) (main : Machine) (cost : Nat → Nat)
    (produce : ∀ s : SAT3, CNFTrace.live (CanonicalTrace.source s) →
       ∃ t ≤ cost s.word.length, main.Runs (main.initial s.word) t (totalInstance s.word z true g).word)
    (s : SAT3) :
    ∃ t ≤ signedDispatchCost g z cost s.word.length,
      (signedDispatchMachine z g main).Runs ((signedDispatchMachine z g main).initial s.word) t
        (totalInstance s.word z true g).word := by
  apply canonicalCaseBlock_runs
  · exact fun h => produce s (WidthPaper.ReductionComplete.Normalize.live_of_case s h)
  · exact fun h => congrArg PathInstance.word (dispatch_fixed_eq s z g true h)
  · exact fun h => congrArg PathInstance.word (dispatch_fixed_eq s z g false h)

theorem polynomialCost_powerBound {cost : Nat → Nat} (h : StepPolynomial cost) :
    ∃ D, ∀ n, cost n ≤ (n+2)^D := by
  obtain ⟨C,e,cap⟩ := h
  have nle (c : Nat) : c ≤ 2^c := by
    induction c with
    | zero => decide
    | succ c ih =>
      rw [Nat.pow_succ]
      have pos : 0 < 2^c := Nat.pow_pos (by decide)
      omega
  refine ⟨C+e,fun n => ?_⟩
  have fac : C ≤ (n+2)^C := (nle C).trans (Nat.pow_le_pow_left (by omega) C)
  have ex : (n+1)^e ≤ (n+2)^e := Nat.pow_le_pow_left (by omega) e
  simpa only [Nat.pow_add] using (cap n).trans (Nat.mul_le_mul fac ex)

/-- Interface for the live numeric layout producer only. Its output is the physical
scalar stream for the very same checked and lifted instance including every signed
clause and exact bag; it is not a preloaded certificate, a separate run, or a
claimed algorithm for producing that stream. -/
def LiveSignedScalarProducer (z : Bool) (g : Nat) (q : Program) (cost : Nat → Nat) : Prop :=
  ∀ s : SAT3, CNFTrace.live (CanonicalTrace.source s) →
    ∃ old : PathInstance, ∃ check : checkedEmitter (CanonicalTrace.prune s) z false = some old,
      ∃ p : old.ValidPath, ∃ hn : old.clauses ≠ [],
        ∃ t ≤ cost s.word.length, q.Runs s.word t
          (scalarStream (pathScalars (liftNumbered old p (checkedEmitter_sound check).2.1 hn g z)))

/-- The serializer and dispatcher are fixed machines. Conversion, canonical case
classification and fixed words are included in a single ordinary charged execution.
No branch condition, budget, layout or scalar tape is supplied to the machine. -/
theorem canonicalSigned_of_liveScalar (z : Bool) (g : Nat) (q : Program) (cost : Nat → Nat)
    (hp : StepPolynomial cost) (hq : LiveSignedScalarProducer z g q cost) :
    CanonicalSignedRuns z g := by
  let lc := fun L => serializeProducedBudget (cost L)
  have live (s : SAT3) (h : CNFTrace.live (CanonicalTrace.source s)) :
      ∃ t ≤ lc s.word.length, (serializeProducedLayout q).Runs
        ((serializeProducedLayout q).initial s.word) t (totalInstance s.word z true g).word := by
    obtain ⟨old,check,p,ne,t,ht,hq'⟩ := hq s h
    let x := liftNumbered old p (checkedEmitter_sound check).2.1 ne g z
    rw [dispatch_lift_eq_total s z g old check p (checkedEmitter_sound check).2.1 ne]
    exact serializeProducedLayout_runs q s.word x t (cost s.word.length) ht hq'
  obtain ⟨D,hd⟩ := polynomialCost_powerBound
    (signedDispatchCost_poly g z (serializeProducedBudget_poly hp))
  refine ⟨.primitive (signedDispatchMachine z g (serializeProducedLayout q)),D,fun s => ?_⟩
  obtain ⟨t,ht,hr⟩ := signedDispatchMachine_runs z g _ lc live s
  exact ⟨t,ht.trans (hd _),.primitive hr⟩

#print axioms dispatch_lift_eq_total
#print axioms dispatch_fixed_eq
#print axioms signedDispatchCost_poly
#print axioms signedDispatchMachine_runs
#print axioms polynomialCost_powerBound
#print axioms canonicalSigned_of_liveScalar

end WidthPaper.ReductionComplete.Normalize

