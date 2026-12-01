import ScheduleExclude

set_option autoImplicit false

namespace WidthPaper.ReductionComplete.Normalize

open ReadTwo CNFCompiler CNFTrace FinalHard.Blocks StackWire

theorem saved_at (q : Store 18) (dst : Bank 18) (w : Word) (fresh value : Nat) :
    saveScheduleResult q dst w fresh value dst = marks value := put_here ..

theorem saved_other (q : Store 18) (dst i : Bank 18) (w : Word) (fresh value : Nat)
    (h₁ : i ≠ dst) (h₂ : i ≠ 6) (h₃ : i ≠ 7) :
    saveScheduleResult q dst w fresh value i = q i := by
  simp only [saveScheduleResult,put_other _ h₁,put_other _ h₂,put_other _ h₃]

theorem ScheduleContext.saved {I : Type} {s : SAT3} {number : I → Nat} {inputs base : Nat}
    {i : Fin (CanonicalTrace.source s).n} {q : Store 18} {old : Table I}
    (context : ScheduleContext s number inputs base i old q) (dst : Bank 18)
    (h₁ : 8 ≤ dst.val) (h₂ : dst.val < 16) (next : Table I) (r : Nat) :
    ScheduleContext s number inputs base i next
      (saveScheduleResult q dst (scheduleWire number inputs next) (inputs+next.length) r) := by
  have ne (j : Bank 18) (h : j.val < 8 ∨ 16 ≤ j.val) : j ≠ dst := by
    intro e
    have eq := congrArg Fin.val e
    omega
  have keep (j : Bank 18) (h : j.val < 6 ∨ 16 ≤ j.val) :
      saveScheduleResult q dst (scheduleWire number inputs next) (inputs+next.length) r j = q j := by
    apply saved_other
    · exact ne j (by omega)
    · intro e
      have eq := congrArg Fin.val e
      change j.val = 6 at eq
      omega
    · intro e
      have eq := congrArg Fin.val e
      change j.val = 7 at eq
      omega
  have d6 : (6 : Bank 18) ≠ dst := ne _ (by decide)
  have d7 : (7 : Bank 18) ≠ dst := ne _ (by decide)
  refine ⟨(keep 0 (by decide)).trans context.rows, (keep 1 (by decide)).trans context.bits,
    (keep 2 (by decide)).trans context.pin, (keep 3 (by decide)).trans context.index,
    ?_,?_,(keep 16 (by decide)).trans context.trueBit,
    (keep 17 (by decide)).trans context.falseBit,(keep 19 (by decide)).trans context.scratch⟩
  · simp only [saveScheduleResult,put_other _ d6,put_other _ (by decide : (6 : Bank 18) ≠ 7),put_here]
  · simp only [saveScheduleResult,put_other _ d7,put_here]

theorem scheduleFrame_grow {B : Block 60} {q z : Store 18} {t M T : Nat}
    (hf : boundedStore q M) (h : B.Run (scheduleFrame q) t (scheduleFrame z))
    (limit : t ≤ T) : boundedStore z (M+T) := by
  intro j
  have a := grow_on_bank h (scheduleBank j)
  change (twoStores z (fun _ : Bank 40 => []) (scheduleBank j)).length ≤
    (twoStores q (fun _ : Bank 40 => []) (scheduleBank j)).length+t at a
  rw [twoStores_left,twoStores_left] at a
  exact a.trans (Nat.add_le_add (hf j) limit)

def binaryOpcode (xor : Bool) : GateOpcode := if xor then .xor else .conj

def binaryGate {I : Type} (xor : Bool) (a b : Register I) : Gate (Register I) :=
  if xor then .xor a b else .and a b

def scheduleGateBudget (M : Nat) : Nat := scheduleCallTime 4 3 M (22*M+20)

theorem scheduleBinary_runs {I : Type} (number : I → Nat) (inputs : Nat) (old : Table I)
    (q : Store 18) (M : Nat) (xor : Bool) (a b dst : Bank 18)
    (ha : a ≠ 19) (hb : b ≠ 19) (hd : dst ≠ 19) (A B : Register I)
    (first : q a = marks (Emitter.registerNumber number inputs A))
    (second : q b = marks (Emitter.registerNumber number inputs B))
    (next : q 6 = marks (inputs+old.length)) (stream : q 7 = scheduleWire number inputs old)
    (scratch : q 19 = []) (fit : boundedStore q M) :
    let run := (emit (binaryGate xor A B)).run old
    ∃ t ≤ scheduleGateBudget M,
      (scheduleGate (binaryOpcode xor) a b dst ha hb hd).Run (scheduleFrame q) t
        (scheduleFrame (saveScheduleResult q dst (scheduleWire number inputs run.2)
          (inputs+run.2.length) (Emitter.registerNumber number inputs run.1))) := by
  dsimp only
  obtain ⟨t,ht,h⟩ := scheduleGate_runs (binaryOpcode xor) a b dst ha hb hd q
    (Emitter.registerNumber number inputs A) (Emitter.registerNumber number inputs B)
    (inputs+old.length) M (scheduleWire number inputs old) first second next stream scratch fit
  have encoded : applyOpcode (binaryOpcode xor) (Emitter.registerNumber number inputs A)
      (Emitter.registerNumber number inputs B) =
      Emitter.numberGate (Emitter.registerNumber number inputs) (binaryGate xor A B) := by cases xor <;> rfl
  rw [encoded,← scheduleWire_append] at h
  refine ⟨t,ht,?_⟩
  rw [CNFTrace.run_emit]
  have E : inputs+(old++[binaryGate xor A B]).length = inputs+old.length+1 := by
    simp [List.length_append,Nat.add_assoc]
  rw [E]
  exact h

theorem scheduleBinaryCurrent_runs {I : Type} {s : SAT3} {number : I → Nat} {inputs base : Nat}
    {i : Fin (CanonicalTrace.source s).n} {q : Store 18} {old : Table I}
    (context : ScheduleContext s number inputs base i old q) (M : Nat)
    (xor : Bool) (a b dst : Bank 18) (ha : a ≠ 19) (hb : b ≠ 19) (hd : dst ≠ 19)
    (A B : Register I) (first : q a = marks (Emitter.registerNumber number inputs A))
    (second : q b = marks (Emitter.registerNumber number inputs B)) (fit : boundedStore q M) :
    let new := (emit (binaryGate xor A B)).run old
    ∃ t ≤ scheduleGateBudget M,
      (scheduleGate (binaryOpcode xor) a b dst ha hb hd).Run (scheduleFrame q) t
        (scheduleFrame (saveScheduleResult q dst (scheduleWire number inputs new.2)
          (inputs+new.2.length) (Emitter.registerNumber number inputs new.1))) :=
  scheduleBinary_runs number inputs old q M xor a b dst ha hb hd A B first second context.next
    context.wire context.scratch fit

def saveStep {I : Type} (number : I → Nat) (inputs : Nat) (q : Store 18) (dst : Bank 18)
    (step : Register I × Table I) : Store 18 :=
  saveScheduleResult q dst (scheduleWire number inputs step.2) (inputs+step.2.length)
    (Emitter.registerNumber number inputs step.1)

theorem saveStep_other {I : Type} (number : I → Nat) (inputs : Nat) (q : Store 18)
    (dst i : Bank 18) (step : Register I × Table I) (h₁ : i ≠ dst)
    (h₂ : i ≠ 6) (h₃ : i ≠ 7) :
    saveStep number inputs q dst step i = q i := saved_other q dst i _ _ _ h₁ h₂ h₃

theorem saveStep_at {I : Type} (number : I → Nat) (inputs : Nat) (q : Store 18)
    (dst : Bank 18) (step : Register I × Table I) :
    saveStep number inputs q dst step dst = marks (Emitter.registerNumber number inputs step.1) :=
  saved_at q dst _ _ _

theorem ScheduleContext.step {I : Type} {s : SAT3} {number : I → Nat} {inputs base : Nat}
    {i : Fin (CanonicalTrace.source s).n} {q : Store 18} {old : Table I}
    (context : ScheduleContext s number inputs base i old q) (dst : Bank 18)
    (h₁ : 8 ≤ dst.val) (h₂ : dst.val < 16) (step : Register I × Table I) :
    ScheduleContext s number inputs base i step.2 (saveStep number inputs q dst step) :=
  context.saved dst h₁ h₂ step.2 _

#print axioms scheduleBinary_runs
#print axioms scheduleFrame_grow

end WidthPaper.ReductionComplete.Normalize
