import ScheduleSize
import ScheduleGateReader

set_option autoImplicit false

namespace WidthPaper.ReductionComplete.Normalize

open ReadTwo CNFTrace CNFCompiler FinalHard.Blocks

private theorem gateRegisterBound {I : Type} [DecidableEq I] (number : I → Nat) (m : Nat)
    (old : Table I) (valid : CodeValid old) (pins : ∀ x, number x < m)
    (r : Register I) (result : ∀ j, r = .inr j → j < old.length) :
    let n := Emitter.numberSchedule number m (r,old)
    n.output ≤ m+old.length ∧
      ∀ g ∈ n.gates.toList, gateOperandA g ≤ m+old.length ∧ gateOperandB g ≤ m+old.length := by
  dsimp only [Emitter.numberSchedule]
  have rank (r : Register I) (good : ∀ j, r = .inr j → j < old.length) :
      Emitter.registerNumber number m r ≤ m+old.length := by
    cases r with
    | inl x =>
      have h := pins x
      change number x ≤ m+old.length
      omega
    | inr x =>
      have h := good x rfl
      change m+x ≤ m+old.length
      omega
  refine ⟨rank r result,?_⟩
  intro g h
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp h
  obtain ⟨pos,whereAt⟩ := List.mem_iff_get.mp ha
  have arg (j : Register I) (mem : j ∈ a.scope) :
      Emitter.registerNumber number m j ≤ m+old.length := by
    apply rank
    intro b hb
    have loc : (Sum.inr b : Register I) ∈ (old.get pos).scope := by rw [whereAt,← hb]; exact mem
    exact (valid pos b loc).trans pos.isLt
  cases a with
  | const c => exact ⟨Nat.zero_le _,Nat.zero_le _⟩
  | not a => exact ⟨arg a (by simp [Gate.scope]),Nat.zero_le _⟩
  | and a b => exact ⟨arg a (by simp [Gate.scope]),arg b (by simp [Gate.scope])⟩
  | xor a b => exact ⟨arg a (by simp [Gate.scope]),arg b (by simp [Gate.scope])⟩

theorem scheduledNetOperandBounds (s : SAT3) (zero : Bool)
    (h : 0 < (normalized (CanonicalTrace.source s)).length) :
    let net := Emitter.scheduledNet (CanonicalTrace.source s) zero h
    let M := gateOrdinalEnvelope s.word.length
    net.output ≤ M ∧
      ∀ g ∈ net.gates.toList, gateOperandA g ≤ M ∧ gateOperandB g ≤ M := by
  dsimp only
  let p := CanonicalTrace.source s
  let k := addressWidth p
  have b := sourceGateOrdinalCap s zero h
  cases zero with
  | false =>
    rw [Emitter.scheduledNet_one] at b ⊢
    let c := checkedOne p h
    have b' : 2*p.n+k+c.table.length ≤ gateOrdinalEnvelope s.word.length := by
      simpa only [Emitter.numberSchedule,List.size_toArray,List.length_map] using b
    have h := gateRegisterBound publicRankOne (2*p.n+k) c.table c.valid
      FinalEmitter.publicRankOne_bound c.result c.resultBound
    exact ⟨h.1.trans b',fun g hg => ⟨(h.2 g hg).1.trans b',(h.2 g hg).2.trans b'⟩⟩
  | true =>
    rw [Emitter.scheduledNet_zero] at b ⊢
    let c := checkedZero p h
    have b' : 2*p.n+k+1+c.table.length ≤ gateOrdinalEnvelope s.word.length := by
      simpa only [Emitter.numberSchedule,List.size_toArray,List.length_map] using b
    have h := gateRegisterBound publicRankZero (2*p.n+k+1) c.table c.valid
      FinalEmitter.publicRankZero_bound c.result c.resultBound
    exact ⟨h.1.trans b',fun g hg => ⟨(h.2 g hg).1.trans b',(h.2 g hg).2.trans b'⟩⟩

#print axioms scheduledNetOperandBounds

end WidthPaper.ReductionComplete.Normalize
