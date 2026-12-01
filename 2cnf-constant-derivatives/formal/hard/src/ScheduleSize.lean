import ScheduleAppendSpec
import RegisterNumbering
import AddressGateInputPoly

set_option autoImplicit false

namespace WidthPaper.ReductionComplete.Normalize

open ReadTwo CNFCompiler CNFTrace FinalHard.Blocks StackWire

private theorem gateWireSize (g : Gate Nat) (M : Nat)
    (b : ∀ x ∈ g.scope, x ≤ M) :
    (numberedGateWord g).length ≤ 4*M+4 := by
  cases g with
  | const v =>
    change 3 ≤ 4*M+4
    omega
  | not a =>
    have ha := b a (by simp [Gate.scope])
    simp only [numberedGateWord,gateOpcodeBits,ordinalField,List.length_append,List.length_cons,
      List.length_nil,field_length,marks_len]
    omega
  | and a c =>
    have ha := b a (by simp [Gate.scope])
    have hc := b c (by simp [Gate.scope])
    simp only [numberedGateWord,gateOpcodeBits,ordinalField,List.length_append,List.length_cons,
      List.length_nil,field_length,marks_len]
    omega
  | xor a c =>
    have ha := b a (by simp [Gate.scope])
    have hc := b c (by simp [Gate.scope])
    simp only [numberedGateWord,gateOpcodeBits,ordinalField,List.length_append,List.length_cons,
      List.length_nil,field_length,marks_len]
    omega

private theorem gateStreamSize (gs : List (Gate Nat)) (M : Nat)
    (bound : ∀ g ∈ gs, ∀ x ∈ g.scope, x ≤ M) :
    (gateStream gs).length ≤ (4*M+4)*gs.length := by
  induction gs with
  | nil => simp [gateStream]
  | cons g gs ih =>
    have head := gateWireSize g M (bound g List.mem_cons_self)
    have tail := ih (fun h hm => bound h (List.mem_cons_of_mem _ hm))
    simp only [gateStream,List.flatMap_cons,List.length_append,List.length_cons,Nat.mul_succ]
    change (gs.flatMap numberedGateWord).length ≤ _ at tail
    omega

private theorem scopedNumber {I : Type} [DecidableEq I] (f : I → Nat) (m : Nat)
    (g : Gate (Register I)) (u : Nat) (h : u ∈ (Emitter.numberGate (Emitter.registerNumber f m) g).scope) :
    ∃ x ∈ g.scope, Emitter.registerNumber f m x = u := by
  cases g <;> simp_all [Gate.scope,Emitter.numberGate] <;> aesop

theorem scheduleWire_bound {I : Type} [DecidableEq I] (number : I → Nat) (inputs : Nat)
    (old : Table I) (valid : CodeValid old) (numberBound : ∀ i, number i < inputs)
    (B : Nat) (size : inputs+old.length ≤ B) :
    (scheduleWire number inputs old).length ≤ (4*B+4)*B := by
  unfold scheduleWire
  rw [List.length_reverse]
  have one : (old.map (Emitter.numberGate (Emitter.registerNumber number inputs))).length ≤ B := by
    rw [List.length_map]
    omega
  apply (gateStreamSize _ B ?_).trans (Nat.mul_le_mul_left _ one)
  intro g hg x hx
  obtain ⟨source,hs,rfl⟩ := List.mem_map.mp hg
  obtain ⟨i,byGate⟩ := List.mem_iff_get.mp hs
  obtain ⟨ref,hr,eq⟩ := scopedNumber number inputs source x hx
  rw [← eq]
  cases ref with
  | inl j =>
    have hv := numberBound j
    change number j ≤ B
    omega
  | inr j =>
    have h : (Sum.inr j : Register I) ∈ (old.get i).scope := by rw [byGate]; exact hr
    have small := valid i j h
    have top := i.isLt
    change inputs+j ≤ B
    omega

def gateOrdinalEnvelope (L : Nat) : Nat :=
  let n := 3*L
  let k := L+1
  let rows := 2*L
  2*n+k+1+(6+k+(10+2*((2*k+2)*rows))*n)

def scheduleUniformCapacity (L : Nat) : Nat :=
  let B := gateOrdinalEnvelope L
  paddedAddressCost L+(4*B+4)*B+2*B+30

theorem rawPaddedWireCap (s : SAT3) : (paddedAddressWord s).length ≤ paddedAddressCost s.word.length := by
  obtain ⟨t,ht,run⟩ := paddedAddressMachine_runs s
  obtain ⟨z,exec,out⟩ := primitive_frame run
  have h := grow_on_bank exec 1
  change (z 1).length ≤ ((paddedAddressMachine.initial s.word).stack 1).length+t at h
  rw [out,show (paddedAddressMachine.initial s.word).stack 1 = [] from rfl,List.length_nil,Nat.zero_add] at h
  exact h.trans ht

theorem source_address_small (s : SAT3) :
    addressWidth (CanonicalTrace.source s) ≤ s.word.length+1 :=
  (CanonicalTrace.address_bit_bound s).trans ((Nat.clog_le_iff_le_pow (by decide)).mpr
    (by have h : s.word.length+1 < 2^(s.word.length+1) := Nat.lt_two_pow_self; omega))

theorem sourceGateOrdinalCap (s : SAT3) (z : Bool)
    (h : 0 < (normalized (CanonicalTrace.source s)).length) :
    (Emitter.scheduledNet (CanonicalTrace.source s) z h).inputs +
      (Emitter.scheduledNet (CanonicalTrace.source s) z h).gates.size ≤ gateOrdinalEnvelope s.word.length := by
  let p := CanonicalTrace.source s
  let k := addressWidth p
  let L := s.word.length
  have N : p.n ≤ 3*L := CanonicalTrace.source_bit_bound s
  have K : k ≤ L+1 := source_address_small s
  have R : 2^k ≤ 2*L := (CanonicalTrace.padded_count_bound s h).2
  have ⟨O,Z⟩ := FinalEmitter.scheduled_gate_sizes s h
  have all : (Emitter.scheduledNet p z h).gates.size ≤ 6+k+(10+2*((2*k+2)*2^k))*p.n := by
    cases z
    · apply O.trans
      change 3+(8+2*((2*k+2)*2^k))*p.n ≤ 6+k+(10+2*((2*k+2)*2^k))*p.n
      have step := Nat.mul_le_mul_right p.n (show 8+2*((2*k+2)*2^k) ≤ 10+2*((2*k+2)*2^k) by omega)
      omega
    · exact Z
  have inputs : (Emitter.scheduledNet p z h).inputs ≤ 2*p.n+k+1 := by
    cases z <;> simp [Emitter.scheduledNet,Emitter.numberSchedule,k]
  have cmp : 2*p.n+k+1+(6+k+(10+2*((2*k+2)*2^k))*p.n) ≤ gateOrdinalEnvelope L := by
    dsimp only [gateOrdinalEnvelope]
    gcongr
  exact (Nat.add_le_add inputs all).trans cmp

#print axioms scheduleWire_bound
#print axioms sourceGateOrdinalCap

end WidthPaper.ReductionComplete.Normalize
