import ScheduleAppendSpec
import ScheduleCursor

set_option autoImplicit false

namespace WidthPaper.ReductionComplete.Normalize

open ReadTwo CNFCompiler CNFTrace FinalHard.Blocks StackWire

def oneVariable {I : Type} {n k : Nat} (p : Pins I n k)
    (rows : Fin (2^k) → Finset (Fin n × Bool)) (i : Fin n)
    (left right : Register I) : Builder I (Register I × Register I) := do
  let factor ← emit (.xor (.inl (p.selector i true)) (.inl (p.selector i false)))
  let left' ← emit (.and left factor)
  let failure ← failureFactor p rows i
  let right' ← emit (.and right failure)
  pure (left',right')

def zeroVariable {I : Type} {n k : Nat} (p : Pins I n k)
    (rows : Fin (2^k) → Finset (Fin n × Bool)) (i : Fin n)
    (prod omitted right : Register I) : Builder I (Register I × Register I × Register I) := do
  let pair ← emit (.and (.inl (p.selector i true)) (.inl (p.selector i false)))
  let x ← emit (.and pair omitted)
  let omitted' ← emit (.xor x prod)
  let prod' ← emit (.and pair prod)
  let failure ← failureFactor p rows i
  let right' ← emit (.and right failure)
  pure (prod',omitted',right')

theorem failureStore_other {I : Type} (number : I → Nat) (inputs : Nat) (q : Store 18)
    (dst : Bank 18) (r : Register I × Table I) (h₈ : dst ≠ 8) (h₉ : dst ≠ 9)
    (h₆ : dst ≠ 6) (h₇ : dst ≠ 7) :
    failureStore number inputs q r dst = q dst := by
  rw [failureStore,put_other _ h₉]
  exact saveStep_other number inputs q 8 dst r h₈ h₆ h₇

theorem failureStore_result {I : Type} (number : I → Nat) (inputs : Nat) (q : Store 18)
    (r : Register I × Table I) :
    failureStore number inputs q r 8 = marks (Emitter.registerNumber number inputs r.1) := by
  rw [failureStore,put_other _ (by decide : (8 : Bank 18) ≠ 9)]
  exact saveStep_at number inputs q 8 r

theorem ScheduleContext.failure {I : Type} {s : SAT3} {number : I → Nat} {inputs base : Nat}
    {i : Fin (CanonicalTrace.source s).n} {q : Store 18} {old : Table I}
    (context : ScheduleContext s number inputs base i old q) (r : Register I × Table I) :
    ScheduleContext s number inputs base i r.2 (failureStore number inputs q r) := by
  have c := context.step 8 (by decide) (by decide) r
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals first
    | exact (put_other _ (by decide) _).trans c.rows
    | exact (put_other _ (by decide) _).trans c.bits
    | exact (put_other _ (by decide) _).trans c.pin
    | exact (put_other _ (by decide) _).trans c.index
    | exact (put_other _ (by decide) _).trans c.next
    | exact (put_other _ (by decide) _).trans c.wire
    | exact (put_other _ (by decide) _).trans c.trueBit
    | exact (put_other _ (by decide) _).trans c.falseBit
    | exact (put_other _ (by decide) _).trans c.scratch

def scheduleOneVariable : Block 60 :=
  (scheduleGate .xor 4 5 13).seq ((scheduleGate .conj 10 13 10).seq ((scheduleFailureFactor).seq (scheduleGate .conj 12 8 12)))

def variableOneBudget (L base k rows M : Nat) : Nat :=
  3*scheduleGateBudget M+failureFactorBudget L base k rows M

theorem scheduleOneVariable_runs {I : Type} (s : SAT3)
    (h : 0 < (CNFTrace.normalized (CanonicalTrace.source s)).length)
    (i : Fin (CanonicalTrace.source s).n)
    (p : Pins I (CanonicalTrace.source s).n (addressWidth (CanonicalTrace.source s)))
    (number : I → Nat) (inputs base : Nat)
    (pinOrder : consecutivePins number p.address (List.finRange (addressWidth (CanonicalTrace.source s))) base)
    (old : Table I) (q : Store 18) (M : Nat)
    (context : ScheduleContext s number inputs base i old q)
    (pos : q 4 = marks (number (p.selector i true)))
    (neg : q 5 = marks (number (p.selector i false)))
    (left : Register I) (leftOn : q 10 = marks (Emitter.registerNumber number inputs left))
    (right : Register I) (rightOn : q 12 = marks (Emitter.registerNumber number inputs right))
    (fit : boundedStore q M) :
    let k := addressWidth (CanonicalTrace.source s)
    let rows := (paddedRankedSourceRows s).length
    let done := (oneVariable p (Emitter.cachedRows (CanonicalTrace.source s) h).get i left right).run old
    TableFits number inputs M done.2 →
    ∃ t ≤ variableOneBudget s.word.length base k rows M, ∃ z,
      scheduleOneVariable.Run (scheduleFrame q) t (scheduleFrame z) ∧
      ScheduleContext s number inputs base i done.2 z ∧
      z 10 = marks (Emitter.registerNumber number inputs done.1.1) ∧
      z 12 = marks (Emitter.registerNumber number inputs done.1.2) ∧
      z 4 = q 4 ∧ z 5 = q 5 ∧ z 15 = q 15 ∧
      boundedStore z M ∧ z 18 = q 18 ∧ z 11 = q 11 := by
  dsimp only
  intro finalCap
  let rows := (paddedRankedSourceRows s).length
  let k := addressWidth (CanonicalTrace.source s)
  let w := (Emitter.cachedRows (CanonicalTrace.source s) h).get
  let v1 := (emit (binaryGate true (.inl (p.selector i true)) (.inl (p.selector i false)))).run old
  let v2 := (emit (binaryGate false left v1.1)).run v1.2
  let v3 := (failureFactor p w i).run v2.2
  let v4 := (emit (binaryGate false right v3.1)).run v3.2
  have cap3 : TableFits number inputs M v3.2 :=
    TableFits.before (p := (emit (binaryGate false right v3.1))) finalCap (appends_emit _)
  have cap2 : TableFits number inputs M v2.2 :=
    TableFits.before (p := (failureFactor p w i)) cap3 (appends_failure p w i)
  have cap1 : TableFits number inputs M v1.2 :=
    TableFits.before (p := (emit (binaryGate false left v1.1))) cap2 (appends_emit _)
  let q1 := saveStep number inputs q 13 v1
  obtain ⟨t1,ht1,run1⟩ := scheduleBinaryCurrent_runs context M true 4 5 13 (by decide) (by decide) (by decide)
    (.inl (p.selector i true)) (.inl (p.selector i false)) pos neg fit
  have c1 : ScheduleContext s number inputs base i v1.2 q1 := context.step 13 (by decide) (by decide) v1
  have fit1 : boundedStore q1 M := boundedEmitStep fit 13 _ old cap1
  have b1_4 : q1 4 = marks (number (p.selector i true)) := (saveStep_other number inputs q 13 4 v1 (by decide) (by decide) (by decide)).trans pos
  have b1_5 : q1 5 = marks (number (p.selector i false)) := (saveStep_other number inputs q 13 5 v1 (by decide) (by decide) (by decide)).trans neg
  have b1_10 : q1 10 = marks (Emitter.registerNumber number inputs left) := (saveStep_other number inputs q 13 10 v1 (by decide) (by decide) (by decide)).trans leftOn
  have b1_12 : q1 12 = marks (Emitter.registerNumber number inputs right) := (saveStep_other number inputs q 13 12 v1 (by decide) (by decide) (by decide)).trans rightOn
  have b1_13 : q1 13 = marks (Emitter.registerNumber number inputs v1.1) := saveStep_at number inputs q 13 v1
  have b1_15 : q1 15 = q 15 := (saveStep_other number inputs q 13 15 v1 (by decide) (by decide) (by decide)).trans rfl
  let q2 := saveStep number inputs q1 10 v2
  obtain ⟨t2,ht2,run2⟩ := scheduleBinaryCurrent_runs c1 M false 10 13 10 (by decide) (by decide) (by decide)
    left v1.1 b1_10 b1_13 fit1
  have c2 : ScheduleContext s number inputs base i v2.2 q2 := c1.step 10 (by decide) (by decide) v2
  have fit2 : boundedStore q2 M := boundedEmitStep fit1 10 _ v1.2 cap2
  have b2_4 : q2 4 = marks (number (p.selector i true)) := (saveStep_other number inputs q1 10 4 v2 (by decide) (by decide) (by decide)).trans b1_4
  have b2_5 : q2 5 = marks (number (p.selector i false)) := (saveStep_other number inputs q1 10 5 v2 (by decide) (by decide) (by decide)).trans b1_5
  have b2_10 : q2 10 = marks (Emitter.registerNumber number inputs v2.1) := saveStep_at number inputs q1 10 v2
  have b2_12 : q2 12 = marks (Emitter.registerNumber number inputs right) := (saveStep_other number inputs q1 10 12 v2 (by decide) (by decide) (by decide)).trans b1_12
  have b2_15 : q2 15 = q 15 := (saveStep_other number inputs q1 10 15 v2 (by decide) (by decide) (by decide)).trans b1_15
  let q3 := failureStore number inputs q2 v3
  obtain ⟨t3,ht3,run3⟩ := scheduleFailureFactor_runs s h i p number inputs base pinOrder v2.2 q2 M
    c2 b2_4 b2_5 fit2
  have c3 : ScheduleContext s number inputs base i v3.2 q3 := c2.failure v3
  have fit3 : boundedStore q3 M := boundedFailureStep fit2 p w i v2.2 cap3
  have b3_4 : q3 4 = marks (number (p.selector i true)) := (failureStore_other number inputs q2 4 v3 (by decide) (by decide) (by decide) (by decide)).trans b2_4
  have b3_5 : q3 5 = marks (number (p.selector i false)) := (failureStore_other number inputs q2 5 v3 (by decide) (by decide) (by decide) (by decide)).trans b2_5
  have b3_8 : q3 8 = marks (Emitter.registerNumber number inputs v3.1) := failureStore_result number inputs q2 v3
  have b3_10 : q3 10 = marks (Emitter.registerNumber number inputs v2.1) := (failureStore_other number inputs q2 10 v3 (by decide) (by decide) (by decide) (by decide)).trans b2_10
  have b3_12 : q3 12 = marks (Emitter.registerNumber number inputs right) := (failureStore_other number inputs q2 12 v3 (by decide) (by decide) (by decide) (by decide)).trans b2_12
  have b3_15 : q3 15 = q 15 := (failureStore_other number inputs q2 15 v3 (by decide) (by decide) (by decide) (by decide)).trans b2_15
  let q4 := saveStep number inputs q3 12 v4
  obtain ⟨t4,ht4,run4⟩ := scheduleBinaryCurrent_runs c3 M false 12 8 12 (by decide) (by decide) (by decide)
    right v3.1 b3_12 b3_8 fit3
  have c4 : ScheduleContext s number inputs base i v4.2 q4 := c3.step 12 (by decide) (by decide) v4
  have fit4 : boundedStore q4 M := boundedEmitStep fit3 12 _ v3.2 finalCap
  have b4_4 : q4 4 = marks (number (p.selector i true)) := (saveStep_other number inputs q3 12 4 v4 (by decide) (by decide) (by decide)).trans b3_4
  have b4_5 : q4 5 = marks (number (p.selector i false)) := (saveStep_other number inputs q3 12 5 v4 (by decide) (by decide) (by decide)).trans b3_5
  have b4_10 : q4 10 = marks (Emitter.registerNumber number inputs v2.1) := (saveStep_other number inputs q3 12 10 v4 (by decide) (by decide) (by decide)).trans b3_10
  have b4_12 : q4 12 = marks (Emitter.registerNumber number inputs v4.1) := saveStep_at number inputs q3 12 v4
  have b4_15 : q4 15 = q 15 := (saveStep_other number inputs q3 12 15 v4 (by decide) (by decide) (by decide)).trans b3_15
  have untouched : q4 11 = q 11 :=
    (saveStep_other number inputs q3 12 11 v4 (by decide) (by decide) (by decide)).trans
      ((failureStore_other number inputs q2 11 v3 (by decide) (by decide) (by decide) (by decide)).trans
        ((saveStep_other number inputs q1 10 11 v2 (by decide) (by decide) (by decide)).trans
          (saveStep_other number inputs q 13 11 v1 (by decide) (by decide) (by decide))))
  have physical := Block.seq_run run1 (Block.seq_run run2 (Block.seq_run run3 (run4)))
  have tagKept : q4 18 = q 18 := by
    rw [show q4 18 = q3 18 from saveStep_other number inputs q3 12 18 v4 (by decide) (by decide) (by decide)]
    rw [show q3 18 = q2 18 from failureStore_other number inputs q2 18 v3 (by decide) (by decide) (by decide) (by decide)]
    rw [show q2 18 = q1 18 from saveStep_other number inputs q1 10 18 v2 (by decide) (by decide) (by decide)]
    rw [show q1 18 = q 18 from saveStep_other number inputs q 13 18 v1 (by decide) (by decide) (by decide)]
  refine ⟨_,?_,q4,physical,c4,b4_10,b4_12,b4_4.trans pos.symm,b4_5.trans neg.symm,b4_15,fit4,tagKept,untouched⟩
  change t3 ≤ failureFactorBudget s.word.length base k rows M at ht3
  change _ ≤ 3*scheduleGateBudget M+failureFactorBudget s.word.length base k rows M
  omega

#print axioms scheduleOneVariable_runs

def scheduleZeroVariable : Block 60 :=
  (scheduleGate .conj 4 5 13).seq ((scheduleGate .conj 13 11 14).seq ((scheduleGate .xor 14 10 11).seq ((scheduleGate .conj 13 10 10).seq ((scheduleFailureFactor).seq (scheduleGate .conj 12 8 12)))))

def variableZeroBudget (L base k rows M : Nat) : Nat :=
  5*scheduleGateBudget M+failureFactorBudget L base k rows M

theorem scheduleZeroVariable_runs {I : Type} (s : SAT3)
    (h : 0 < (CNFTrace.normalized (CanonicalTrace.source s)).length)
    (i : Fin (CanonicalTrace.source s).n)
    (p : Pins I (CanonicalTrace.source s).n (addressWidth (CanonicalTrace.source s)))
    (number : I → Nat) (inputs base : Nat)
    (pinOrder : consecutivePins number p.address (List.finRange (addressWidth (CanonicalTrace.source s))) base)
    (old : Table I) (q : Store 18) (M : Nat)
    (context : ScheduleContext s number inputs base i old q)
    (pos : q 4 = marks (number (p.selector i true)))
    (neg : q 5 = marks (number (p.selector i false)))
    (prod : Register I) (prodOn : q 10 = marks (Emitter.registerNumber number inputs prod))
    (omitted : Register I) (omittedOn : q 11 = marks (Emitter.registerNumber number inputs omitted))
    (right : Register I) (rightOn : q 12 = marks (Emitter.registerNumber number inputs right))
    (fit : boundedStore q M) :
    let k := addressWidth (CanonicalTrace.source s)
    let rows := (paddedRankedSourceRows s).length
    let done := (zeroVariable p (Emitter.cachedRows (CanonicalTrace.source s) h).get i prod omitted right).run old
    TableFits number inputs M done.2 →
    ∃ t ≤ variableZeroBudget s.word.length base k rows M, ∃ z,
      scheduleZeroVariable.Run (scheduleFrame q) t (scheduleFrame z) ∧
      ScheduleContext s number inputs base i done.2 z ∧
      z 10 = marks (Emitter.registerNumber number inputs done.1.1) ∧
      z 11 = marks (Emitter.registerNumber number inputs done.1.2.1) ∧
      z 12 = marks (Emitter.registerNumber number inputs done.1.2.2) ∧
      z 4 = q 4 ∧ z 5 = q 5 ∧ z 15 = q 15 ∧
      boundedStore z M ∧ z 18 = q 18 := by
  dsimp only
  intro finalCap
  let rows := (paddedRankedSourceRows s).length
  let k := addressWidth (CanonicalTrace.source s)
  let w := (Emitter.cachedRows (CanonicalTrace.source s) h).get
  let v1 := (emit (binaryGate false (.inl (p.selector i true)) (.inl (p.selector i false)))).run old
  let v2 := (emit (binaryGate false v1.1 omitted)).run v1.2
  let v3 := (emit (binaryGate true v2.1 prod)).run v2.2
  let v4 := (emit (binaryGate false v1.1 prod)).run v3.2
  let v5 := (failureFactor p w i).run v4.2
  let v6 := (emit (binaryGate false right v5.1)).run v5.2
  have cap5 : TableFits number inputs M v5.2 :=
    TableFits.before (p := (emit (binaryGate false right v5.1))) finalCap (appends_emit _)
  have cap4 : TableFits number inputs M v4.2 :=
    TableFits.before (p := (failureFactor p w i)) cap5 (appends_failure p w i)
  have cap3 : TableFits number inputs M v3.2 :=
    TableFits.before (p := (emit (binaryGate false v1.1 prod))) cap4 (appends_emit _)
  have cap2 : TableFits number inputs M v2.2 :=
    TableFits.before (p := (emit (binaryGate true v2.1 prod))) cap3 (appends_emit _)
  have cap1 : TableFits number inputs M v1.2 :=
    TableFits.before (p := (emit (binaryGate false v1.1 omitted))) cap2 (appends_emit _)
  let q1 := saveStep number inputs q 13 v1
  obtain ⟨t1,ht1,run1⟩ := scheduleBinaryCurrent_runs context M false 4 5 13 (by decide) (by decide) (by decide)
    (.inl (p.selector i true)) (.inl (p.selector i false)) pos neg fit
  have c1 : ScheduleContext s number inputs base i v1.2 q1 := context.step 13 (by decide) (by decide) v1
  have fit1 : boundedStore q1 M := boundedEmitStep fit 13 _ old cap1
  have b1_4 : q1 4 = marks (number (p.selector i true)) := (saveStep_other number inputs q 13 4 v1 (by decide) (by decide) (by decide)).trans pos
  have b1_5 : q1 5 = marks (number (p.selector i false)) := (saveStep_other number inputs q 13 5 v1 (by decide) (by decide) (by decide)).trans neg
  have b1_10 : q1 10 = marks (Emitter.registerNumber number inputs prod) := (saveStep_other number inputs q 13 10 v1 (by decide) (by decide) (by decide)).trans prodOn
  have b1_11 : q1 11 = marks (Emitter.registerNumber number inputs omitted) := (saveStep_other number inputs q 13 11 v1 (by decide) (by decide) (by decide)).trans omittedOn
  have b1_12 : q1 12 = marks (Emitter.registerNumber number inputs right) := (saveStep_other number inputs q 13 12 v1 (by decide) (by decide) (by decide)).trans rightOn
  have b1_13 : q1 13 = marks (Emitter.registerNumber number inputs v1.1) := saveStep_at number inputs q 13 v1
  have b1_15 : q1 15 = q 15 := (saveStep_other number inputs q 13 15 v1 (by decide) (by decide) (by decide)).trans rfl
  let q2 := saveStep number inputs q1 14 v2
  obtain ⟨t2,ht2,run2⟩ := scheduleBinaryCurrent_runs c1 M false 13 11 14 (by decide) (by decide) (by decide)
    v1.1 omitted b1_13 b1_11 fit1
  have c2 : ScheduleContext s number inputs base i v2.2 q2 := c1.step 14 (by decide) (by decide) v2
  have fit2 : boundedStore q2 M := boundedEmitStep fit1 14 _ v1.2 cap2
  have b2_4 : q2 4 = marks (number (p.selector i true)) := (saveStep_other number inputs q1 14 4 v2 (by decide) (by decide) (by decide)).trans b1_4
  have b2_5 : q2 5 = marks (number (p.selector i false)) := (saveStep_other number inputs q1 14 5 v2 (by decide) (by decide) (by decide)).trans b1_5
  have b2_10 : q2 10 = marks (Emitter.registerNumber number inputs prod) := (saveStep_other number inputs q1 14 10 v2 (by decide) (by decide) (by decide)).trans b1_10
  have b2_11 : q2 11 = marks (Emitter.registerNumber number inputs omitted) := (saveStep_other number inputs q1 14 11 v2 (by decide) (by decide) (by decide)).trans b1_11
  have b2_12 : q2 12 = marks (Emitter.registerNumber number inputs right) := (saveStep_other number inputs q1 14 12 v2 (by decide) (by decide) (by decide)).trans b1_12
  have b2_13 : q2 13 = marks (Emitter.registerNumber number inputs v1.1) := (saveStep_other number inputs q1 14 13 v2 (by decide) (by decide) (by decide)).trans b1_13
  have b2_14 : q2 14 = marks (Emitter.registerNumber number inputs v2.1) := saveStep_at number inputs q1 14 v2
  have b2_15 : q2 15 = q 15 := (saveStep_other number inputs q1 14 15 v2 (by decide) (by decide) (by decide)).trans b1_15
  let q3 := saveStep number inputs q2 11 v3
  obtain ⟨t3,ht3,run3⟩ := scheduleBinaryCurrent_runs c2 M true 14 10 11 (by decide) (by decide) (by decide)
    v2.1 prod b2_14 b2_10 fit2
  have c3 : ScheduleContext s number inputs base i v3.2 q3 := c2.step 11 (by decide) (by decide) v3
  have fit3 : boundedStore q3 M := boundedEmitStep fit2 11 _ v2.2 cap3
  have b3_4 : q3 4 = marks (number (p.selector i true)) := (saveStep_other number inputs q2 11 4 v3 (by decide) (by decide) (by decide)).trans b2_4
  have b3_5 : q3 5 = marks (number (p.selector i false)) := (saveStep_other number inputs q2 11 5 v3 (by decide) (by decide) (by decide)).trans b2_5
  have b3_10 : q3 10 = marks (Emitter.registerNumber number inputs prod) := (saveStep_other number inputs q2 11 10 v3 (by decide) (by decide) (by decide)).trans b2_10
  have b3_11 : q3 11 = marks (Emitter.registerNumber number inputs v3.1) := saveStep_at number inputs q2 11 v3
  have b3_12 : q3 12 = marks (Emitter.registerNumber number inputs right) := (saveStep_other number inputs q2 11 12 v3 (by decide) (by decide) (by decide)).trans b2_12
  have b3_13 : q3 13 = marks (Emitter.registerNumber number inputs v1.1) := (saveStep_other number inputs q2 11 13 v3 (by decide) (by decide) (by decide)).trans b2_13
  have b3_15 : q3 15 = q 15 := (saveStep_other number inputs q2 11 15 v3 (by decide) (by decide) (by decide)).trans b2_15
  let q4 := saveStep number inputs q3 10 v4
  obtain ⟨t4,ht4,run4⟩ := scheduleBinaryCurrent_runs c3 M false 13 10 10 (by decide) (by decide) (by decide)
    v1.1 prod b3_13 b3_10 fit3
  have c4 : ScheduleContext s number inputs base i v4.2 q4 := c3.step 10 (by decide) (by decide) v4
  have fit4 : boundedStore q4 M := boundedEmitStep fit3 10 _ v3.2 cap4
  have b4_4 : q4 4 = marks (number (p.selector i true)) := (saveStep_other number inputs q3 10 4 v4 (by decide) (by decide) (by decide)).trans b3_4
  have b4_5 : q4 5 = marks (number (p.selector i false)) := (saveStep_other number inputs q3 10 5 v4 (by decide) (by decide) (by decide)).trans b3_5
  have b4_10 : q4 10 = marks (Emitter.registerNumber number inputs v4.1) := saveStep_at number inputs q3 10 v4
  have b4_11 : q4 11 = marks (Emitter.registerNumber number inputs v3.1) := (saveStep_other number inputs q3 10 11 v4 (by decide) (by decide) (by decide)).trans b3_11
  have b4_12 : q4 12 = marks (Emitter.registerNumber number inputs right) := (saveStep_other number inputs q3 10 12 v4 (by decide) (by decide) (by decide)).trans b3_12
  have b4_15 : q4 15 = q 15 := (saveStep_other number inputs q3 10 15 v4 (by decide) (by decide) (by decide)).trans b3_15
  let q5 := failureStore number inputs q4 v5
  obtain ⟨t5,ht5,run5⟩ := scheduleFailureFactor_runs s h i p number inputs base pinOrder v4.2 q4 M
    c4 b4_4 b4_5 fit4
  have c5 : ScheduleContext s number inputs base i v5.2 q5 := c4.failure v5
  have fit5 : boundedStore q5 M := boundedFailureStep fit4 p w i v4.2 cap5
  have b5_4 : q5 4 = marks (number (p.selector i true)) := (failureStore_other number inputs q4 4 v5 (by decide) (by decide) (by decide) (by decide)).trans b4_4
  have b5_5 : q5 5 = marks (number (p.selector i false)) := (failureStore_other number inputs q4 5 v5 (by decide) (by decide) (by decide) (by decide)).trans b4_5
  have b5_8 : q5 8 = marks (Emitter.registerNumber number inputs v5.1) := failureStore_result number inputs q4 v5
  have b5_10 : q5 10 = marks (Emitter.registerNumber number inputs v4.1) := (failureStore_other number inputs q4 10 v5 (by decide) (by decide) (by decide) (by decide)).trans b4_10
  have b5_11 : q5 11 = marks (Emitter.registerNumber number inputs v3.1) := (failureStore_other number inputs q4 11 v5 (by decide) (by decide) (by decide) (by decide)).trans b4_11
  have b5_12 : q5 12 = marks (Emitter.registerNumber number inputs right) := (failureStore_other number inputs q4 12 v5 (by decide) (by decide) (by decide) (by decide)).trans b4_12
  have b5_15 : q5 15 = q 15 := (failureStore_other number inputs q4 15 v5 (by decide) (by decide) (by decide) (by decide)).trans b4_15
  let q6 := saveStep number inputs q5 12 v6
  obtain ⟨t6,ht6,run6⟩ := scheduleBinaryCurrent_runs c5 M false 12 8 12 (by decide) (by decide) (by decide)
    right v5.1 b5_12 b5_8 fit5
  have c6 : ScheduleContext s number inputs base i v6.2 q6 := c5.step 12 (by decide) (by decide) v6
  have fit6 : boundedStore q6 M := boundedEmitStep fit5 12 _ v5.2 finalCap
  have b6_4 : q6 4 = marks (number (p.selector i true)) := (saveStep_other number inputs q5 12 4 v6 (by decide) (by decide) (by decide)).trans b5_4
  have b6_5 : q6 5 = marks (number (p.selector i false)) := (saveStep_other number inputs q5 12 5 v6 (by decide) (by decide) (by decide)).trans b5_5
  have b6_10 : q6 10 = marks (Emitter.registerNumber number inputs v4.1) := (saveStep_other number inputs q5 12 10 v6 (by decide) (by decide) (by decide)).trans b5_10
  have b6_11 : q6 11 = marks (Emitter.registerNumber number inputs v3.1) := (saveStep_other number inputs q5 12 11 v6 (by decide) (by decide) (by decide)).trans b5_11
  have b6_12 : q6 12 = marks (Emitter.registerNumber number inputs v6.1) := saveStep_at number inputs q5 12 v6
  have b6_15 : q6 15 = q 15 := (saveStep_other number inputs q5 12 15 v6 (by decide) (by decide) (by decide)).trans b5_15
  have physical := Block.seq_run run1 (Block.seq_run run2 (Block.seq_run run3 (Block.seq_run run4 (Block.seq_run run5 (run6)))))
  have tagKept : q6 18 = q 18 := by
    rw [show q6 18 = q5 18 from saveStep_other number inputs q5 12 18 v6 (by decide) (by decide) (by decide)]
    rw [show q5 18 = q4 18 from failureStore_other number inputs q4 18 v5 (by decide) (by decide) (by decide) (by decide)]
    rw [show q4 18 = q3 18 from saveStep_other number inputs q3 10 18 v4 (by decide) (by decide) (by decide)]
    rw [show q3 18 = q2 18 from saveStep_other number inputs q2 11 18 v3 (by decide) (by decide) (by decide)]
    rw [show q2 18 = q1 18 from saveStep_other number inputs q1 14 18 v2 (by decide) (by decide) (by decide)]
    rw [show q1 18 = q 18 from saveStep_other number inputs q 13 18 v1 (by decide) (by decide) (by decide)]
  refine ⟨_,?_,q6,physical,c6,b6_10,b6_11,b6_12,b6_4.trans pos.symm,b6_5.trans neg.symm,b6_15 ,fit6,tagKept⟩
  change t5 ≤ failureFactorBudget s.word.length base k rows M at ht5
  change _ ≤ 5*scheduleGateBudget M+failureFactorBudget s.word.length base k rows M
  omega

#print axioms scheduleZeroVariable_runs

end WidthPaper.ReductionComplete.Normalize
