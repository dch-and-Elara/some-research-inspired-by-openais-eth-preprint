import GateCount
import PositiveLine

open CNFTrace CNFCompiler

namespace WidthPaper.FinalEmitter

private theorem bitRank_lt_two (b : Bool) : bitRank b < 2 := by cases b <;> decide

private theorem bitRank_inj : Function.Injective bitRank := by
  intro a b h
  cases a <;> cases b <;> first | rfl | contradiction

theorem publicRankOne_bound (v : AddrVars (Fin n) (Fin k)) :
    publicRankOne v < 2*n+k := by
  rcases v with ⟨i,b⟩ | j
  · have hb := bitRank_lt_two (!b)
    have hi := i.isLt
    change 2*i.val+bitRank (!b) < 2*n+k
    omega
  · have hj := j.isLt
    change 2*n+j.val < 2*n+k
    omega

theorem publicRankOne_injective : Function.Injective (@publicRankOne n k) := by
  intro a b h
  rcases a with ⟨i,v⟩ | i <;> rcases b with ⟨j,w⟩ | j
  · change 2*i.val+bitRank (!v) = 2*j.val+bitRank (!w) at h
    have hv := bitRank_lt_two (!v)
    have hw := bitRank_lt_two (!w)
    have hij : i = j := Fin.ext (by omega)
    have hvw := bitRank_inj (show bitRank (!v) = bitRank (!w) by omega)
    have : v = w := by cases v <;> cases w <;> first | rfl | contradiction
    rw [hij,this]
  · change 2*i.val+bitRank (!v) = 2*n+j.val at h
    have := i.isLt
    have := bitRank_lt_two (!v)
    omega
  · change 2*n+i.val = 2*j.val+bitRank (!w) at h
    have := j.isLt
    have := bitRank_lt_two (!w)
    omega
  · exact congrArg Sum.inr (Fin.ext (by change 2*n+i.val = 2*n+j.val at h; omega))

theorem publicRankZero_bound (v : ZeroVars (Fin n) (Fin k)) :
    publicRankZero v < 2*n+k+1 := by
  rcases v with i | ⟨⟩
  · exact (publicRankOne_bound i).trans (Nat.lt_succ_self _)
  · exact Nat.lt_succ_self _

theorem publicRankZero_injective : Function.Injective (@publicRankZero n k) := by
  intro a b h
  rcases a with i | ⟨⟩ <;> rcases b with j | ⟨⟩
  · exact congrArg Sum.inl (publicRankOne_injective h)
  · have := publicRankOne_bound i
    change publicRankOne i = 2*n+k at h
    omega
  · have := publicRankOne_bound j
    change 2*n+k = publicRankOne j at h
    omega
  · rfl

def typedNumber {I : Type} (rank : I → Nat) (m : Nat) : I ⊕ Fin g → Nat :=
  Sum.elim rank (fun j => m+j.val)

theorem typedNumber_injective {I : Type} (rank : I → Nat) (m : Nat)
    (hr : Function.Injective rank) (hm : ∀ x, rank x < m) :
    Function.Injective (typedNumber (g := g) rank m) := by
  intro a b h
  rcases a with a | a <;> rcases b with b | b
  · exact congrArg Sum.inl (hr h)
  · change rank a = m+b.val at h
    have := hm a
    omega
  · change m+a.val = rank b at h
    have := hm b
    omega
  · exact congrArg Sum.inr (Fin.ext (by change m+a.val = m+b.val at h; omega))

/-- This is the exact register numbering of the machine-facing emitter.
There is no gap between selector/address/tag IDs and the fresh registers. -/
noncomputable def typedWireEquiv {I : Type} [Fintype I] (rank : I → Nat) (m g : Nat)
    (hr : Function.Injective rank) (hm : ∀ x, rank x < m) (hc : Fintype.card I = m) :
    (I ⊕ Fin g) ≃ Fin (m+g) := by
  let f (x : I ⊕ Fin g) : Fin (m+g) := ⟨typedNumber rank m x,by
    cases x with
    | inl x => exact (hm x).trans_le (Nat.le_add_right ..)
    | inr j => exact Nat.add_lt_add_left j.isLt m⟩
  have hi : Function.Injective f := by
    intro a b he
    exact typedNumber_injective rank m hr hm (congrArg Fin.val he)
  exact Equiv.ofBijective f ⟨hi,(Fintype.bijective_iff_injective_and_card f).mpr
    ⟨hi,by simp [hc]⟩ |>.2⟩

theorem typedWireEquiv_val {I : Type} [Fintype I] (rank : I → Nat) (m g : Nat)
    (hr : Function.Injective rank) (hm : ∀ x, rank x < m) (hc : Fintype.card I = m)
    (x : I ⊕ Fin g) : (typedWireEquiv rank m g hr hm hc x).val = typedNumber rank m x := rfl

theorem lower_number {I : Type} [DecidableEq I] (rank : I → Nat) (m : Nat)
    (j : Fin g) (op : Gate (Register I)) (h : ∀ k, Sum.inr k ∈ op.scope → k < j.val) :
    Emitter.numberGate (typedNumber rank m ∘ liftWire j) (lowerGate j.val op h) =
      Emitter.numberGate (Emitter.registerNumber rank m) op := by
  cases op with
  | const b => rfl
  | not r => cases r <;> rfl
  | and a b | xor a b => cases a <;> cases b <;> rfl

theorem scheduled_checked_gate {I : Type} [DecidableEq I] (c : Checked I)
    (rank : I → Nat) (m : Nat) (j : Fin c.table.length) :
    let net := Emitter.numberSchedule rank m (c.result,c.table)
    net.gates[j.val]'(by simp [net,Emitter.numberSchedule]) =
      Emitter.numberGate (typedNumber rank m ∘ liftWire j) (c.gates j) := by
  simp only [Emitter.numberSchedule,List.getElem_toArray,List.getElem_map]
  exact (lower_number rank m j (c.table.get j) (c.valid j)).symm

theorem scheduled_checked_output {I : Type} [DecidableEq I] (c : Checked I)
    (rank : I → Nat) (m : Nat) :
    (Emitter.numberSchedule rank m (c.result,c.table)).output = typedNumber rank m c.out := by
  rcases c with ⟨table,valid,result,hr⟩
  cases result <;> rfl

#print axioms publicRankOne_injective
#print axioms publicRankZero_injective
#print axioms typedWireEquiv_val
#print axioms scheduled_checked_gate
#print axioms scheduled_checked_output

end WidthPaper.FinalEmitter
