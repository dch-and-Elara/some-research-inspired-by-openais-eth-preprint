import ScheduleLivePositive
import ScheduleCanonicalCase
import AddressCostPoly

set_option autoImplicit false

namespace WidthPaper.ReductionComplete.Normalize

open ReadTwo FinalHard.Blocks StackWire CNFTrace Emitter FinalTail

def canonicalPositiveMachine (z : Bool) : Machine :=
  (canonicalCaseBlock (livePositiveMachine z) (fixedInstance z true).word (fixedInstance z false).word).machine

def canonicalPositiveBudget (L : Nat) (z : Bool) : Nat :=
  6*L+2+(4*addressRowsCost L+13)+
    (livePositiveBudget L z+2*max (fixedInstance z true).word.length (fixedInstance z false).word.length+5)

theorem canonicalPositiveBudget_poly (z : Bool) : StepPolynomial (fun L => canonicalPositiveBudget L z) := by
  let c := StepPolynomial.constant
  exact ((((c 6).mul StepPolynomial.identity).add (c 2)).add
    (((c 4).mul addressRowsCost_poly).add (c 13))).add
    (((livePositiveBudget_poly z).add (c (2*max (fixedInstance z true).word.length
      (fixedInstance z false).word.length))).add (c 5))

private theorem live_of_case (s : SAT3) (h : specificationCase s = .useSchedule) :
    CNFTrace.live (CanonicalTrace.source s) := by
  let rows := CNFTrace.normalized (CanonicalTrace.source s)
  change (if [] ∈ rows then AddressCase.emptyClause else
    if rows.length ≤ 1 then AddressCase.triviallyYes else AddressCase.useSchedule) = _ at h
  by_cases he : [] ∈ rows
  · simp [he] at h
  · by_cases hs : rows.length ≤ 1
    · simp [he,hs] at h
    · exact ⟨he,show 1 < rows.length by omega⟩

private theorem fixed_of_case (s : SAT3) (z answer : Bool)
    (h : specificationCase s = (if answer then .triviallyYes else .emptyClause)) :
    positiveInput (CanonicalTrace.prune s) z = .fixed answer := by
  let p := CanonicalTrace.source s
  let rows := CNFTrace.normalized p
  change (if [] ∈ rows then PositiveInput.fixed false else
    if hp : 1 < rows.length then PositiveInput.nontrivial p.n
      (scheduledNet p z (Nat.zero_lt_of_lt hp)) else PositiveInput.fixed true) = _
  change (if [] ∈ rows then AddressCase.emptyClause else
    if rows.length ≤ 1 then AddressCase.triviallyYes else AddressCase.useSchedule) = _ at h
  by_cases he : [] ∈ rows
  · cases answer <;> simp [he] at h ⊢
  · by_cases hs : rows.length ≤ 1
    · have nh : ¬ 1 < rows.length := by omega
      cases answer <;> simp [he,hs,nh] at h ⊢
    · cases answer <;> simp [he,hs] at h

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 4096 in
/-- Run one positive machine on every canonical binary SAT3 word. The
same machine gates the nondegenerate producer and the two fixed outputs. -/
theorem canonicalPositiveMachine_runs (s : SAT3) (z : Bool) :
    ∃ x : PathInstance, checkedEmitter (CanonicalTrace.prune s) z false = some x ∧
      x.ValidPath ∧ x.Positive ∧ x.UnitFree ∧ x.width ≤ widthBound s.word ∧
      (x.yes (if z then 0 else 1) ↔ SAT3Language s.word) ∧
      ∃ t ≤ canonicalPositiveBudget s.word.length z,
        (canonicalPositiveMachine z).Runs ((canonicalPositiveMachine z).initial s.word) t x.word := by
  obtain ⟨x,checked,_,_,valid,pos,unit,width⟩ := positive_checked_all s z
  have fixed (ans : Bool) (e : specificationCase s = (if ans then .triviallyYes else .emptyClause)) :
      x.word = (fixedInstance z ans).word :=
    congrArg PathInstance.word (Option.some.inj
      ((checked_positive_functional checked).symm.trans (functional_from_fixed (fixed_of_case s z ans e))))
  have liveRun (e : specificationCase s = .useSchedule) :
      ∃ u ≤ livePositiveBudget s.word.length z,
        (livePositiveMachine z).Runs ((livePositiveMachine z).initial s.word) u x.word := by
    obtain ⟨y,hy,u,hu,A⟩ := livePositiveMachine_runs s z (live_of_case s e)
    have h : y = x := Option.some.inj (hy.symm.trans checked)
    exact ⟨u,hu,h ▸ A⟩
  have R := canonicalCaseBlock_runs (livePositiveMachine z) (fixedInstance z true).word
    (fixedInstance z false).word s x.word (livePositiveBudget s.word.length z) liveRun (fixed true) (fixed false)
  exact ⟨x,checked,valid,pos,unit,width,positive_actual_sat s z checked,R⟩

#print axioms canonicalPositiveBudget_poly
#print axioms canonicalPositiveMachine_runs

end WidthPaper.ReductionComplete.Normalize

