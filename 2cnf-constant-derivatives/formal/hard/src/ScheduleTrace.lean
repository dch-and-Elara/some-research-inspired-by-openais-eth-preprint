import ScheduleCore
import FiniteCompiler

namespace CNFTrace

open CNFCompiler Crown

def BitAt (a : I → Bool) (z : List Bool) (r : Register I) (v : Bit) : Prop :=
  Represents a z r (decide (v = 1))

theorem b_bit (v : Bit) : b (decide (v = 1)) = v := by
  have h : ∀ x : Bit, b (decide (x = 1)) = x := by decide
  exact h v

theorem bit_b (x : Bool) : decide (b x = 1) = x := by cases x <;> decide

theorem BitAt.mono {a : I → Bool} {z z' : List Bool} {r : Register I} {v : Bit}
    (h : BitAt a z r v) (he : Extends z z') : BitAt a z' r v :=
  Represents.mono h he

theorem BitAt.read_b {a : I → Bool} {z : List Bool} {r : Register I} {v : Bit}
    (h : BitAt a z r v) : b (read a z r) = v := by
  have he := (show Represents a z r (decide (v = 1)) from h).2
  rw [he,b_bit]

theorem bitAt_input (a : I → Bool) (z : List Bool) (i : I) :
    BitAt a z (.inl i) (b (a i)) := by
  unfold BitAt
  rw [bit_b]
  exact represents_input a z i

private theorem sim_to_bit [DecidableEq I] {a : I → Bool} {z : List Bool}
    {p : Builder I (Register I)} {v : Bool}
    (h : Simulation a z p v (Represents a)) : Simulation a z p (b v) (BitAt a) := by
  intro t u he hm
  obtain ⟨u',h₁,h₂,h₃⟩ := h t u he hm
  exact ⟨u',h₁,h₂,by simpa [BitAt,bit_b] using h₃⟩

private theorem b_xor' (x y : Bool) : b (Bool.xor x y) = b x + b y := by
  cases x <;> cases y <;> decide

private theorem b_not' (x : Bool) : b (!x) = 1 + b x := by cases x <;> decide

theorem sim_const [DecidableEq I] (a : I → Bool) (z : List Bool) (v : Bool) :
    Simulation a z (emit (.const v)) (b v) (BitAt a) :=
  sim_to_bit (sim_gate _ (fun _ => false) (by simp [Gate.scope]))

theorem sim_one [DecidableEq I] (a : I → Bool) (z : List Bool) :
    Simulation a z (emit (.const true)) 1 (BitAt a) := sim_const a z true

theorem sim_zero [DecidableEq I] (a : I → Bool) (z : List Bool) :
    Simulation a z (emit (.const false)) 0 (BitAt a) := sim_const a z false

theorem sim_not [DecidableEq I] {a : I → Bool} {z : List Bool} {r : Register I} {v : Bit}
    (h : BitAt a z r v) :
    Simulation a z (emit (.not r)) (1 + v) (BitAt a) := by
  have hs := sim_to_bit (sim_gate (.not r) (read a z)
    (by intro p hp; have : p = r := by simpa [Gate.scope] using hp
        subst p
        exact ⟨(show Represents a z r _ from h).1,rfl⟩))
  simpa [Gate.eval,b_not',h.read_b] using hs

theorem sim_and [DecidableEq I] {a : I → Bool} {z : List Bool} {r s : Register I} {v w : Bit}
    (h : BitAt a z r v) (h' : BitAt a z s w) :
    Simulation a z (emit (.and r s)) (v * w) (BitAt a) := by
  have hs := sim_to_bit (sim_gate (.and r s) (read a z)
    (by intro p hp
        rcases (show p = r ∨ p = s from by simpa [Gate.scope] using hp) with h₁ | h₂
        · subst p
          exact ⟨(show Represents a z r _ from h).1,rfl⟩
        · subst p
          exact ⟨(show Represents a z s _ from h').1,rfl⟩))
  simpa [Gate.eval,b_and,h.read_b,h'.read_b] using hs

theorem sim_xor [DecidableEq I] {a : I → Bool} {z : List Bool} {r s : Register I} {v w : Bit}
    (h : BitAt a z r v) (h' : BitAt a z s w) :
    Simulation a z (emit (.xor r s)) (v + w) (BitAt a) := by
  have hs := sim_to_bit (sim_gate (.xor r s) (read a z)
    (by intro p hp
        rcases (show p = r ∨ p = s from by simpa [Gate.scope] using hp) with h₁ | h₂
        · subst p
          exact ⟨(show Represents a z r _ from h).1,rfl⟩
        · subst p
          exact ⟨(show Represents a z s _ from h').1,rfl⟩))
  simpa [Gate.eval,b_xor',h.read_b,h'.read_b] using hs

private def boundRef (j : Nat) (r : Register I) (h : ∀ k, r = .inr k → k < j) :
    I ⊕ Fin j :=
  match r with
  | .inl i => .inl i
  | .inr k => .inr ⟨k,h k rfl⟩

def lowerGate [DecidableEq I] (j : Nat) : (g : Gate (Register I)) →
    (∀ k, Sum.inr k ∈ g.scope → k < j) → Gate (I ⊕ Fin j)
  | .const v, _ => .const v
  | .not r, h => .not (boundRef j r (fun k he => h k (by simp [Gate.scope,he])))
  | .and r s, h =>
    .and (boundRef j r (fun k he => h k (by simp [Gate.scope,he])))
      (boundRef j s (fun k he => h k (by simp [Gate.scope,he])))
  | .xor r s, h =>
    .xor (boundRef j r (fun k he => h k (by simp [Gate.scope,he])))
      (boundRef j s (fun k he => h k (by simp [Gate.scope,he])))

def lower [DecidableEq I] (t : Table I) (h : CodeValid t) : Netlist I t.length :=
  fun j => lowerGate j.val (t.get j) (h j)

private theorem read_boundRef (a : I → Bool) (z : List Bool) (j : Nat)
    (r : Register I) (h : ∀ k, r = .inr k → k < j) :
    (Sum.elim a (fun i : Fin j => z[i.val]?.getD false)) (boundRef j r h) =
      read a (z.take j) r := by
  cases r with
  | inl i => rfl
  | inr k =>
    have hk := h k rfl
    simp [boundRef,read,List.getElem?_take_of_lt hk]

private theorem lowerGate_eval [DecidableEq I] (a : I → Bool) (z : List Bool)
    (j : Fin m) (g : Gate (Register I)) (h : ∀ k, Sum.inr k ∈ g.scope → k < j.val) :
    (lowerGate j.val g h).eval ((Sum.elim a (fun i : Fin m => z[i.val]?.getD false)) ∘ liftWire j) =
      g.eval (read a (z.take j.val)) := by
  have hw (r : Register I) (hr : ∀ k, r = .inr k → k < j.val) :
      (Sum.elim a (fun i : Fin m => z[i.val]?.getD false)) (liftWire j (boundRef j.val r hr)) =
        read a (z.take j.val) r := by
    cases r <;> exact read_boundRef a z j.val _ hr
  cases g <;> simp [lowerGate,Gate.eval,hw]

theorem lower_model [DecidableEq I] {t : Table I} {a : I → Bool} {z : List Bool}
    (h : Model a t z) :
    (fun j : Fin t.length => z[j.val]?.getD false) = trace (lower t h.2.1) a := by
  apply trace_unique
  intro j
  exact (h.2.2 j).trans (lowerGate_eval a z j (t.get j) (h.2.1 j)).symm

end CNFTrace
