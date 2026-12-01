import PublicPhases
import PrivateCut
import PrivateSchedule

open CNFTrace CNFCompiler

namespace WidthPaper.FinalEmitter

private theorem startOne {I : Type} (S : I → Prop) :
    PinSafe S (do
      let l ← emit (.const true)
      let r ← emit (.const true)
      pure (l,r) : Builder I (Register I × Register I)) bothInternal := by
  refine pins_bind (pins_emit (g := .const true) trivial) (fun l hl => ?_)
  refine pins_bind (pins_emit (g := .const true) trivial) (fun r hr => ?_)
  exact pins_pure (show bothInternal (l,r) from ⟨hl,hr⟩)

private theorem startZero {I : Type} (S : I → Prop) :
    PinSafe S (do
      let _ ← emit (.const true)
      let r ← emit (.const true)
      let p ← emit (.const true)
      let t ← emit (.const false)
      pure (p,t,r) : Builder I (Register I × Register I × Register I)) allInternal := by
  refine pins_bind (pins_emit (g := .const true) trivial) (fun _ _ => ?_)
  refine pins_bind (pins_emit (g := .const true) trivial) (fun r hr => ?_)
  refine pins_bind (pins_emit (g := .const true) trivial) (fun p hp => ?_)
  refine pins_bind (pins_emit (g := .const false) trivial) (fun t ht => ?_)
  exact pins_pure (show allInternal (p,t,r) from ⟨hp,ht,hr⟩)

private theorem finishOne {I : Type} (S : I → Prop) (x : Register I × Register I)
    (hx : bothInternal x) : PinSafe S (emit (.xor x.1 x.2)) internal :=
  pins_emit ⟨internal_public hx.1 S, internal_public hx.2 S⟩

private theorem finishZero {I : Type} {S : I → Prop} (pin : Fin k → I) (ha : ∀ y, S (pin y))
    (tag : I) (htag : S tag) (x : Register I × Register I × Register I) (hx : allInternal x) :
    PinSafe S (do
      let tagged ← emit (.and x.2.1 (.inl tag))
      let guarded ← andAddress pin (List.finRange k) tagged
      emit (.xor guarded x.2.2)) internal := by
  refine pins_bind (pins_emit (g := .and x.2.1 (.inl tag)) ⟨internal_public hx.2.1 S,htag⟩)
    (fun tg ht => ?_)
  refine pins_bind (andAddress_pins pin ha _ tg ht) (fun g hg => ?_)
  exact pins_emit ⟨internal_public hg S,internal_public hx.2.2 S⟩

theorem programOne_phases {I : Type} {S : I → Prop} (p : Pins I n k)
    (ha : ∀ y, S (p.address y)) (rows : Fin (2^k) → Finset (Fin n × Bool)) :
    PhaseSafe (S :: (List.finRange n).map (blockPins S p) ++ [S])
      (programOne p rows) internal := by
  have hh := phases_bind (PhaseSafe.of_pins (startOne S))
    (Bs := (List.finRange n).map (blockPins S p) ++ [S])
    (q := fun x => scanOne p rows (List.finRange n) x.1 x.2 >>= fun y => emit (.xor y.1 y.2))
    (fun x hx =>
      phases_bind (scanOne_phases p ha rows _ x.1 x.2 hx.1 hx.2)
        (Bs := [S]) (fun y hy => PhaseSafe.of_pins (finishOne S y hy)))
  exact hh

theorem programZero_phases {I : Type} {S : I → Prop} (p : Pins I n k)
    (ha : ∀ y, S (p.address y)) (tag : I) (ht : S tag)
    (rows : Fin (2^k) → Finset (Fin n × Bool)) :
    PhaseSafe (S :: (List.finRange n).map (blockPins S p) ++ [S])
      (programZero p tag rows) internal := by
  have hh := phases_bind (PhaseSafe.of_pins (startZero S))
    (Bs := (List.finRange n).map (blockPins S p) ++ [S])
    (q := fun x => scanZero p rows (List.finRange n) x.1 x.2.1 x.2.2 >>= fun y => do
      let a ← emit (.and y.2.1 (.inl tag))
      let b ← andAddress p.address (List.finRange k) a
      emit (.xor b y.2.2))
    (fun x hx =>
      phases_bind (scanZero_phases p ha rows _ x.1 x.2.1 x.2.2 hx.1 hx.2.1 hx.2.2)
        (Bs := [S]) (fun y hy => PhaseSafe.of_pins (finishZero p.address ha tag ht y hy)))
  exact hh

theorem publicGate_scope {I : Type} [DecidableEq I] {A : I → Prop}
    {g : Gate (Register I)} (h : publicGate A g) {v : I} (hv : Sum.inl v ∈ g.scope) : A v := by
  cases g with
  | const => simp [Gate.scope] at hv
  | not r =>
    have he : .inl v = r := by simpa [Gate.scope] using hv
    subst r
    exact h
  | and r s | xor r s =>
    have he : Sum.inl v = r ∨ Sum.inl v = s := by simpa [Gate.scope] using hv
    rcases he with rfl | rfl
    · exact h.1
    · exact h.2

/-- The public endpoint criterion uses the real operand scopes. -/
def PublicSpan {I : Type} [DecidableEq I] (t : Table I) (j : Nat) (v : I) : Prop :=
  ∃ a b : Fin t.length, a.val ≤ j ∧ j ≤ b.val ∧
    Sum.inl v ∈ (t.get a).scope ∧ Sum.inl v ∈ (t.get b).scope

theorem GatePhases.operand {I : Type} [DecidableEq I] {As : List (I → Prop)} {t : Table I}
    (h : GatePhases As t) (j : Fin t.length) {v : I} (hv : Sum.inl v ∈ (t.get j).scope) :
    ∃ A ∈ As, A v := by
  induction h with
  | nil => exact Fin.elim0 j
  | @cons A As u w hu hw ih =>
    by_cases hj : j.val < u.length
    · have he : (u++w).get j = u.get ⟨j.val,hj⟩ := by
        simp only [List.get_eq_getElem,List.getElem_append_left hj]
      exact ⟨A,List.mem_cons_self ..,publicGate_scope (hu _ (List.get_mem ..)) (he ▸ hv)⟩
    · let k : Fin w.length := ⟨j.val-u.length,by have hh := j.isLt; simp only [List.length_append] at hh; omega⟩
      have he : (u++w).get j = w.get k := by
        simp only [List.get_eq_getElem,List.getElem_append_right (Nat.le_of_not_gt hj),k]
      obtain ⟨B,hB,hv'⟩ := ih k (he ▸ hv)
      exact ⟨B,List.mem_cons_of_mem A hB,hv'⟩

theorem GatePhases.cut {I : Type} [DecidableEq I] {As : List (I → Prop)} {t : Table I}
    (h : GatePhases As t) (S : I → Prop)
    (hs : ∀ A ∈ As, ∀ v, S v → A v)
    (hd : As.Pairwise (fun A B => ∀ v, A v → B v → S v))
    (j : Nat) (hj : j < t.length) :
    ∃ A ∈ As, ∀ v, PublicSpan t j v → A v := by
  induction h generalizing j with
  | nil => simp at hj
  | @cons A As u w hu hw ih =>
    obtain ⟨hdA,hdAs⟩ := List.pairwise_cons.mp hd
    by_cases hc : j < u.length
    · refine ⟨A,List.mem_cons_self ..,?_⟩
      rintro v ⟨a,b,ha,hb,hoa,hob⟩
      have ha' : a.val < u.length := by omega
      have he : (u++w).get a = u.get ⟨a.val,ha'⟩ := by
        simp only [List.get_eq_getElem,List.getElem_append_left ha']
      exact publicGate_scope (hu _ (List.get_mem ..)) (he ▸ hoa)
    · have hcut : j-u.length < w.length := by simp only [List.length_append] at hj; omega
      obtain ⟨B,hB,hcap⟩ := ih (fun C hC => hs C (List.mem_cons_of_mem _ hC))
        hdAs (j-u.length) hcut
      refine ⟨B,List.mem_cons_of_mem _ hB,?_⟩
      rintro v ⟨a,b,ha,hb,hoa,hob⟩
      have hb' : u.length ≤ b.val := by omega
      let b' : Fin w.length := ⟨b.val-u.length,by
        have hh := b.isLt
        simp only [List.length_append] at hh
        omega⟩
      have hbe : (u++w).get b = w.get b' := by
        simp only [List.get_eq_getElem,List.getElem_append_right hb',b']
      by_cases ha' : a.val < u.length
      · have he : (u++w).get a = u.get ⟨a.val,ha'⟩ := by
          simp only [List.get_eq_getElem,List.getElem_append_left ha']
        have hvA := publicGate_scope (hu _ (List.get_mem ..)) (he ▸ hoa)
        obtain ⟨C,hC,hvC⟩ := hw.operand b' (hbe ▸ hob)
        exact hs B (List.mem_cons_of_mem _ hB) v (hdA C hC v hvA hvC)
      · let a' : Fin w.length := ⟨a.val-u.length,by
          have hh := a.isLt
          simp only [List.length_append] at hh
          omega⟩
        have hae : (u++w).get a = w.get a' := by
          simp only [List.get_eq_getElem,List.getElem_append_right (Nat.le_of_not_gt ha'),a']
        exact hcap v ⟨a',b',by dsimp [a']; omega, by dsimp [b']; omega,hae ▸ hoa,hbe ▸ hob⟩

end WidthPaper.FinalEmitter
