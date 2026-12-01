import RegisterNumbering
import RawPositive

open CNFTrace CNFCompiler

namespace WidthPaper.FinalEmitter

theorem publicCardOne (n k : Nat) : Fintype.card (AddrVars (Fin n) (Fin k)) = 2*n+k := by
  change Fintype.card ((Fin n × Bool) ⊕ Fin k) = _
  simp [Nat.mul_comm]

theorem publicCardZero (n k : Nat) : Fintype.card (ZeroVars (Fin n) (Fin k)) = 2*n+k+1 := by
  change Fintype.card (((Fin n × Bool) ⊕ Fin k) ⊕ Unit) = _
  simp [Nat.mul_comm]

noncomputable def oneNumericWires (p : SAT3) (h : live p) :
    (AddrVars (Fin p.n) (Fin (addressWidth p)) ⊕ Fin (OneChecked p h).table.length) ≃
      Fin (2*p.n+addressWidth p+(OneChecked p h).table.length) :=
  typedWireEquiv publicRankOne _ _ publicRankOne_injective publicRankOne_bound (publicCardOne ..)

noncomputable def zeroNumericWires (p : SAT3) (h : live p) :
    (ZeroVars (Fin p.n) (Fin (addressWidth p)) ⊕ Fin (ZeroChecked p h).table.length) ≃
      Fin (2*p.n+addressWidth p+1+(ZeroChecked p h).table.length) :=
  typedWireEquiv publicRankZero _ _ publicRankZero_injective publicRankZero_bound (publicCardZero ..)

theorem actual_word_one_input (s : SAT3) (h : live (CanonicalTrace.source s)) :
    let p := CanonicalTrace.source s
    let c := OneChecked p h
    let e := oneNumericWires p h
    let net := Emitter.scheduledNet p false (Nat.zero_lt_of_lt h.2)
    Emitter.positiveInput (CanonicalTrace.prune s) false = .nontrivial p.n net ∧
      net.inputs = 2*p.n+addressWidth p ∧ net.gates.size = c.table.length ∧
      net.output = (e c.out).val ∧
      ∀ j : Fin c.table.length, net.gates[j.val]? =
        some (Emitter.numberGate (Fin.val ∘ e ∘ liftWire j) (c.gates j)) := by
  dsimp only
  let p := CanonicalTrace.source s
  have hb := (CanonicalTrace.actual_positive_inputs s h).1
  rw [Emitter.scheduledNet_one]
  refine ⟨hb,rfl,by simp [Emitter.numberSchedule,emittedOne,OneChecked,checkedOne,certify],?_,?_⟩
  · exact scheduled_checked_output (OneChecked p h) publicRankOne (2*p.n+addressWidth p)
  · intro j
    have he := scheduled_checked_gate (OneChecked p h) publicRankOne (2*p.n+addressWidth p) j
    rw [Array.getElem?_eq_getElem]
    · exact congrArg some he
    · simp [Emitter.numberSchedule,emittedOne,checkedOne,certify]

theorem actual_word_zero_input (s : SAT3) (h : live (CanonicalTrace.source s)) :
    let p := CanonicalTrace.source s
    let c := ZeroChecked p h
    let e := zeroNumericWires p h
    let net := Emitter.scheduledNet p true (Nat.zero_lt_of_lt h.2)
    Emitter.positiveInput (CanonicalTrace.prune s) true = .nontrivial p.n net ∧
      net.inputs = 2*p.n+addressWidth p+1 ∧ net.gates.size = c.table.length ∧
      net.output = (e c.out).val ∧
      ∀ j : Fin c.table.length, net.gates[j.val]? =
        some (Emitter.numberGate (Fin.val ∘ e ∘ liftWire j) (c.gates j)) := by
  dsimp only
  let p := CanonicalTrace.source s
  have hb := (CanonicalTrace.actual_positive_inputs s h).2
  rw [Emitter.scheduledNet_zero]
  refine ⟨hb,rfl,by simp [Emitter.numberSchedule,emittedZero,ZeroChecked,checkedZero,certify],?_,?_⟩
  · exact scheduled_checked_output (ZeroChecked p h) publicRankZero (2*p.n+addressWidth p+1)
  · intro j
    have he := scheduled_checked_gate (ZeroChecked p h) publicRankZero (2*p.n+addressWidth p+1) j
    rw [Array.getElem?_eq_getElem]
    · exact congrArg some he
    · simp [Emitter.numberSchedule,emittedZero,checkedZero,certify]

#print axioms actual_word_one_input
#print axioms actual_word_zero_input

end WidthPaper.FinalEmitter
