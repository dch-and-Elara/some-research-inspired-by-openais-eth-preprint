import GateCount

open CNFTrace CNFCompiler

namespace WidthPaper.FinalEmitter

def publicRefs {I : Type} (A : I → Prop) : Register I → Prop
  | .inl i => A i
  | .inr _ => True

def publicGate {I : Type} (A : I → Prop) : Gate (Register I) → Prop
  | .const _ => True
  | .not r => publicRefs A r
  | .and r s | .xor r s => publicRefs A r ∧ publicRefs A s

def PinSafe {I B : Type} (A : I → Prop) (p : Builder I B) (out : B → Prop) : Prop :=
  ∀ t, ∃ u, (p.run t).2 = t ++ u ∧ (∀ g ∈ u, publicGate A g) ∧ out (p.run t).1

def internal {I : Type} (r : Register I) : Prop := ∃ j, r = .inr j

theorem internal_public {I : Type} {r : Register I} (h : internal r) (A : I → Prop) :
    publicRefs A r := by
  obtain ⟨_,rfl⟩ := h
  trivial

theorem pins_pure {I B : Type} {A : I → Prop} {a : B} {out : B → Prop}
    (h : out a) : PinSafe A (pure a : Builder I B) out :=
  fun t => ⟨[],by change t = t ++ []; simp,by simp,h⟩

theorem pins_emit {I : Type} {A : I → Prop} {g : Gate (Register I)}
    (h : publicGate A g) : PinSafe A (emit g) internal :=
  fun _ => ⟨[g],rfl,by simpa using h,⟨_,rfl⟩⟩

theorem pins_bind {I B C : Type} {A : I → Prop} {p : Builder I B} {q : B → Builder I C}
    {mid : B → Prop} {out : C → Prop}
    (hp : PinSafe A p mid) (hq : ∀ x, mid x → PinSafe A (q x) out) :
    PinSafe A (p >>= q) out := by
  intro t
  obtain ⟨a,ha,hag,he⟩ := hp t
  obtain ⟨b,hb,hbg,hout⟩ := hq _ he (p.run t).2
  refine ⟨a++b,?_,?_,hout⟩
  · change ((q (p.run t).1).run (p.run t).2).2 = _
    rw [hb,ha,List.append_assoc]
  · intro g hg
    exact (List.mem_append.mp hg).elim (hag g) (hbg g)

theorem pins_mono {I B : Type} {A A' : I → Prop} {p : Builder I B} {out : B → Prop}
    (h : PinSafe A p out) (hh : ∀ i, A i → A' i) : PinSafe A' p out := by
  intro t
  obtain ⟨u,hu,hg,he⟩ := h t
  have hw (r : Register I) : publicRefs A r → publicRefs A' r := by
    cases r
    · exact hh _
    · exact id
  refine ⟨u,hu,?_,he⟩
  intro g hg'
  have hx := hg g hg'
  cases g with
  | const => trivial
  | not r => exact hw r hx
  | and r s | xor r s => exact ⟨hw r hx.1,hw s hx.2⟩

theorem select_pins {I : Type} {A : I → Prop} {v : I} (hv : A v) (b : Bool) :
    PinSafe A (selectBit v b) (publicRefs A) := by
  cases b
  · intro t
    obtain ⟨u,hu,hg,hout⟩ := (pins_emit (g := .not (.inl v)) hv) t
    exact ⟨u,hu,hg,internal_public hout A⟩
  · exact pins_pure hv

theorem addressAnd_pins {I : Type} {A : I → Prop} (pin : Fin k → I) (hpin : ∀ y, A (pin y))
    (j : Fin (2^k)) (ys : List (Fin k)) (r : Register I) (hr : internal r) :
    PinSafe A (addressAnd pin j ys r) internal := by
  induction ys generalizing r with
  | nil => exact pins_pure hr
  | cons y ys ih =>
    unfold addressAnd
    exact pins_bind (select_pins (hpin y) _) (fun s hs =>
      pins_bind (pins_emit (g := .and r s) ⟨internal_public hr A,hs⟩) ih)

theorem addressEq_pins {I : Type} {A : I → Prop} (pin : Fin k → I) (hpin : ∀ y, A (pin y))
    (j : Fin (2^k)) : PinSafe A (addressEq pin j) internal := by
  unfold addressEq
  exact pins_bind (pins_emit (g := .const true) trivial) (addressAnd_pins pin hpin j _)

theorem xorRows_pins {I : Type} {A : I → Prop} (pin : Fin k → I) (hpin : ∀ y, A (pin y))
    (js : List (Fin (2^k))) (r : Register I) (hr : internal r) :
    PinSafe A (xorRows pin js r) internal := by
  induction js generalizing r with
  | nil => exact pins_pure hr
  | cons j js ih =>
    unfold xorRows
    exact pins_bind (addressEq_pins pin hpin j) (fun eq he =>
      pins_bind (pins_emit (g := .xor r eq) ⟨internal_public hr A,internal_public he A⟩) ih)

theorem excludes_pins {I : Type} {A : I → Prop} (p : Pins I n k)
    (ha : ∀ y, A (p.address y)) (rows : Fin (2^k) → Finset (Fin n × Bool)) (i : Fin n) (v : Bool) :
    PinSafe A (excludes p rows i v) internal := by
  unfold excludes
  exact pins_bind (pins_emit (g := .const true) trivial) (xorRows_pins p.address ha _)

theorem failure_pins {I : Type} {A : I → Prop} (p : Pins I n k)
    (ha : ∀ y, A (p.address y)) (rows : Fin (2^k) → Finset (Fin n × Bool)) (i : Fin n)
    (hs : ∀ b, A (p.selector i b)) : PinSafe A (failureFactor p rows i) internal := by
  unfold failureFactor
  refine pins_bind (excludes_pins p ha rows i true) (fun a hₐ => ?_)
  refine pins_bind (pins_emit (g := .and (.inl (p.selector i true)) a)
    ⟨hs true,internal_public hₐ A⟩) (fun r hr => ?_)
  refine pins_bind (excludes_pins p ha rows i false) (fun b hb => ?_)
  refine pins_bind (pins_emit (g := .and (.inl (p.selector i false)) b)
    ⟨hs false,internal_public hb A⟩) (fun s hs' => ?_)
  exact pins_emit ⟨internal_public hr A,internal_public hs' A⟩

theorem andAddress_pins {I : Type} {A : I → Prop} (pin : Fin k → I)
    (ha : ∀ y, A (pin y)) (ys : List (Fin k)) (r : Register I) (hr : internal r) :
    PinSafe A (andAddress pin ys r) internal := by
  induction ys generalizing r with
  | nil => exact pins_pure hr
  | cons y ys ih =>
    unfold andAddress
    exact pins_bind (pins_emit (g := .and r (.inl (pin y))) ⟨internal_public hr A,ha y⟩) ih

end WidthPaper.FinalEmitter
