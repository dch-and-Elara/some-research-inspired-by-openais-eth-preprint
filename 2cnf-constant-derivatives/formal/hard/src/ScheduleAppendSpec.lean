import ScheduleFailure
import GateCount

set_option autoImplicit false

namespace WidthPaper.ReductionComplete.Normalize

open CNFTrace CNFCompiler FinalHard.Blocks

def AppendsGates {I A : Type} (p : Builder I A) : Prop :=
  ∀ old, ∃ delta, (p.run old).2 = old++delta

theorem appends_pure {I A : Type} (v : A) : AppendsGates (pure v : Builder I A) :=
  fun old => ⟨[],(List.append_nil old).symm⟩

theorem appends_emit {I : Type} (g : Gate (Register I)) : AppendsGates (emit g) :=
  fun _ => ⟨[g],rfl⟩

theorem appends_bind {I A B : Type} {p : Builder I A} {f : A → Builder I B}
    (head : AppendsGates p) (rest : ∀ a, AppendsGates (f a)) :
    AppendsGates (p >>= f) := by
  intro old
  obtain ⟨a,ha⟩ := head old
  obtain ⟨b,hb⟩ := rest (p.run old).1 (p.run old).2
  refine ⟨a++b,?_⟩
  change ((f (p.run old).1).run (p.run old).2).2 = _
  rw [hb,ha,List.append_assoc]

def FreshResult {I : Type} (p : Builder I (Register I)) : Prop :=
  ∀ old, ∃ j, (p.run old).1 = .inr j ∧ j < (p.run old).2.length

private theorem fresh_emit {I : Type} (g : Gate (Register I)) : FreshResult (emit g) := by
  intro old
  refine ⟨old.length,rfl,?_⟩
  simp only [run_emit,List.length_append,List.length_singleton,Nat.lt_add_one]

private theorem fresh_bind {I A : Type} {p : Builder I A} {f : A → Builder I (Register I)}
    (h : ∀ a, FreshResult (f a)) : FreshResult (p >>= f) := by
  intro old
  exact h (p.run old).1 (p.run old).2

private theorem appends_addressAnd {I : Type} {k : Nat}
    (p : Fin k → I) (j : Fin (2^k)) (ys : List (Fin k)) (r : Register I) :
    AppendsGates (addressAnd p j ys r) := by
  induction ys generalizing r with
  | nil => exact appends_pure _
  | cons y ys ih =>
    have bit : AppendsGates (selectBit (p y) (j.val.testBit y.val)) := by
      unfold selectBit
      split
      · exact appends_pure _
      · exact appends_emit _
    exact appends_bind bit (fun _ => appends_bind (appends_emit _) (fun _ => ih _))

private theorem appends_addressEq {I : Type} {k : Nat} (p : Fin k → I) (j : Fin (2^k)) :
    AppendsGates (addressEq p j) :=
  appends_bind (appends_emit _) (fun _ => appends_addressAnd p j _ _)

private theorem scanXor_append {I : Type} {k : Nat} (p : Fin k → I) (ys : List (Fin (2^k)))
    (r : Register I) : AppendsGates (xorRows p ys r) := by
  induction ys generalizing r with
  | nil => exact appends_pure _
  | cons y ys ih =>
    exact appends_bind (appends_addressEq p y) (fun _ => appends_bind (appends_emit _) (fun _ => ih _))

private theorem scanXor_result {I : Type} {k : Nat} (p : Fin k → I) (ys : List (Fin (2^k)))
    (r : Register I) (old : Table I)
    (before : ∃ j, r = .inr j ∧ j < old.length) :
    ∃ j, ((xorRows p ys r).run old).1 = .inr j ∧ j < ((xorRows p ys r).run old).2.length := by
  induction ys generalizing r old with
  | nil => exact before
  | cons y ys ih =>
    let step := (addressEq p y).run old
    let acc := (emit (.xor r step.1)).run step.2
    exact ih acc.1 acc.2 (fresh_emit _ _)

theorem appends_exclusion {I : Type} {n k : Nat} (p : Pins I n k)
    (rows : Fin (2^k) → Finset (Fin n × Bool)) (i : Fin n) (sign : Bool) :
    AppendsGates (excludes p rows i sign) :=
  appends_bind (appends_emit _) (fun _ => scanXor_append _ _ _)

theorem result_exclusion {I : Type} {n k : Nat} (p : Pins I n k)
    (rows : Fin (2^k) → Finset (Fin n × Bool)) (i : Fin n) (sign : Bool) :
    FreshResult (excludes p rows i sign) := by
  intro old
  let c := (emit (.const true : Gate (Register I))).run old
  exact scanXor_result p.address _ c.1 c.2 (fresh_emit _ _)

theorem appends_failure {I : Type} {n k : Nat} (p : Pins I n k)
    (rows : Fin (2^k) → Finset (Fin n × Bool)) (i : Fin n) :
    AppendsGates (failureFactor p rows i) :=
  appends_bind (appends_exclusion _ _ _ _) (fun _ =>
    appends_bind (appends_emit _) (fun _ =>
      appends_bind (appends_exclusion _ _ _ _) (fun _ =>
        appends_bind (appends_emit _) (fun _ => appends_emit _))))

theorem result_failure {I : Type} {n k : Nat} (p : Pins I n k)
    (rows : Fin (2^k) → Finset (Fin n × Bool)) (i : Fin n) :
    FreshResult (failureFactor p rows i) :=
  fresh_bind (fun _ => fresh_bind (fun _ => fresh_bind (fun _ => fresh_bind (fun _ => fresh_emit _))))

theorem gate_step_length {I : Type} (g : Gate (Register I)) (old : Table I) :
    ((emit g).run old).2.length = old.length+1 := by rw [run_emit,List.length_append,List.length_singleton]

def TableFits {I : Type} (number : I → Nat) (inputs : Nat) (M : Nat) (old : Table I) : Prop :=
  inputs+old.length ≤ M ∧ (scheduleWire number inputs old).length ≤ M

theorem TableFits.before {I A : Type} {number : I → Nat} {inputs M : Nat} {old : Table I}
    {p : Builder I A} (h : TableFits number inputs M (p.run old).2) (ap : AppendsGates p) :
    TableFits number inputs M old := by
  obtain ⟨tail,eq⟩ := ap old
  unfold TableFits at *
  rw [eq] at h
  obtain ⟨a,b⟩ := h
  simp only [List.length_append] at a
  simp only [scheduleWire,List.map_append,gateStream,List.flatMap_append,List.length_reverse,List.length_append] at b ⊢
  exact ⟨by omega,by omega⟩

theorem boundedSaveStep {I : Type} {number : I → Nat} {inputs M : Nat} {q : Store 18}
    (fit : boundedStore q M) (dst : Bank 18) (step : Register I × Table I)
    (cap : TableFits number inputs M step.2) (reg : Emitter.registerNumber number inputs step.1 ≤ M) :
    boundedStore (saveStep number inputs q dst step) M := by
  apply ((fit.put 6 _ (by rw [marks_len]; exact cap.1)).put 7 _ cap.2).put dst
  rw [marks_len]
  exact reg

theorem boundedEmitStep {I : Type} {number : I → Nat} {inputs M : Nat} {q : Store 18}
    (fit : boundedStore q M) (dst : Bank 18) (g : Gate (Register I)) (old : Table I)
    (cap : TableFits number inputs M ((emit g).run old).2) :
    boundedStore (saveStep number inputs q dst ((emit g).run old)) M := by
  apply boundedSaveStep fit dst _ cap
  have limit := cap.1
  rw [gate_step_length] at limit
  change inputs+old.length ≤ M
  omega

theorem boundedFailureStep {I : Type} {n k : Nat} {number : I → Nat} {inputs M : Nat} {q : Store 18}
    (fit : boundedStore q M) (p : Pins I n k)
    (rows : Fin (2^k) → Finset (Fin n × Bool)) (i : Fin n) (old : Table I)
    (cap : TableFits number inputs M ((failureFactor p rows i).run old).2) :
    boundedStore (failureStore number inputs q ((failureFactor p rows i).run old)) M := by
  obtain ⟨j,a,b⟩ := result_failure p rows i old
  have limit := cap.1
  have reg : Emitter.registerNumber number inputs ((failureFactor p rows i).run old).1 ≤ M := by
    rw [a]
    change inputs+j ≤ M
    omega
  exact (boundedSaveStep fit 8 _ cap reg).put 9 [] (Nat.zero_le M)

#print axioms appends_failure
#print axioms boundedFailureStep
#print axioms result_failure

end WidthPaper.ReductionComplete.Normalize
