import PublicLifetime

open CNFTrace CNFCompiler

namespace WidthPaper.FinalEmitter

/-- Each list entry is an allowed public footprint for a consecutive
block of the original trace, including empty blocks. -/
inductive GatePhases {I : Type} : List (I → Prop) → Table I → Prop
  | nil : GatePhases [] []
  | cons (A : I → Prop) {As : List (I → Prop)} {u v : Table I}
      (hu : ∀ g ∈ u, publicGate A g) (hv : GatePhases As v) :
      GatePhases (A::As) (u++v)

theorem GatePhases.append {I : Type} {As Bs : List (I → Prop)} {u v : Table I}
    (hu : GatePhases As u) (hv : GatePhases Bs v) : GatePhases (As++Bs) (u++v) := by
  induction hu with
  | nil => simpa only [List.nil_append] using hv
  | cons A hu ht ih => simpa only [List.cons_append,List.append_assoc] using .cons A hu ih

def PhaseSafe {I B : Type} (As : List (I → Prop)) (p : Builder I B) (out : B → Prop) : Prop :=
  ∀ t, ∃ u, (p.run t).2 = t ++ u ∧ GatePhases As u ∧ out (p.run t).1

theorem PhaseSafe.of_pins {I B : Type} {A : I → Prop} {p : Builder I B} {out : B → Prop}
    (hp : PinSafe A p out) : PhaseSafe [A] p out := by
  intro t
  obtain ⟨u,hu,hg,he⟩ := hp t
  exact ⟨u,hu,by simpa only [List.append_nil] using GatePhases.cons A hg .nil,he⟩

theorem phases_pure {I B : Type} {a : B} {out : B → Prop}
    (h : out a) : PhaseSafe [] (pure a : Builder I B) out :=
  fun t => ⟨[],by change t = t ++ []; simp,.nil,h⟩

theorem phases_bind {I B C : Type} {As Bs : List (I → Prop)}
    {p : Builder I B} {q : B → Builder I C} {mid : B → Prop} {out : C → Prop}
    (hp : PhaseSafe As p mid) (hq : ∀ x, mid x → PhaseSafe Bs (q x) out) :
    PhaseSafe (As++Bs) (p >>= q) out := by
  intro t
  obtain ⟨a,ha,hag,he⟩ := hp t
  obtain ⟨b,hb,hbg,hout⟩ := hq _ he (p.run t).2
  refine ⟨a++b,?_,hag.append hbg,hout⟩
  change ((q (p.run t).1).run (p.run t).2).2 = _
  rw [hb,ha,List.append_assoc]

def blockPins {I : Type} (shared : I → Prop) (p : Pins I n k) (i : Fin n) (v : I) : Prop :=
  shared v ∨ ∃ b, p.selector i b = v

def stepOne {I : Type} (p : Pins I n k) (rows : Fin (2^k) → Finset (Fin n × Bool))
    (i : Fin n) (l r : Register I) : Builder I (Register I × Register I) := do
  let f ← emit (.xor (.inl (p.selector i true)) (.inl (p.selector i false)))
  let l' ← emit (.and l f)
  let f' ← failureFactor p rows i
  let r' ← emit (.and r f')
  pure (l',r')

def stepZero {I : Type} (p : Pins I n k) (rows : Fin (2^k) → Finset (Fin n × Bool))
    (i : Fin n) (a b r : Register I) : Builder I (Register I × Register I × Register I) := do
  let xy ← emit (.and (.inl (p.selector i true)) (.inl (p.selector i false)))
  let x ← emit (.and xy b)
  let b' ← emit (.xor x a)
  let a' ← emit (.and xy a)
  let f ← failureFactor p rows i
  let r' ← emit (.and r f)
  pure (a',b',r')

def bothInternal {I : Type} (x : Register I × Register I) : Prop :=
  internal x.1 ∧ internal x.2

def allInternal {I : Type} (x : Register I × Register I × Register I) : Prop :=
  internal x.1 ∧ internal x.2.1 ∧ internal x.2.2

private theorem stepOne_pins {I : Type} {S : I → Prop} (p : Pins I n k) (ha : ∀ y, S (p.address y))
    (rows : Fin (2^k) → Finset (Fin n × Bool)) (i : Fin n)
    (l r : Register I) (hl : internal l) (hr : internal r) :
    PinSafe (blockPins S p i) (stepOne p rows i l r) bothInternal := by
  let A := blockPins S p i
  have hs (b : Bool) : A (p.selector i b) := .inr ⟨b,rfl⟩
  unfold stepOne
  refine pins_bind (pins_emit (A := A) (g := .xor (.inl (p.selector i true))
    (.inl (p.selector i false))) ⟨hs true,hs false⟩) (fun f hf => ?_)
  refine pins_bind (pins_emit (g := .and l f) ⟨internal_public hl A,internal_public hf A⟩)
    (fun l' hl' => ?_)
  refine pins_bind (failure_pins p (fun y => Or.inl (ha y)) rows i hs) (fun f' hf' => ?_)
  refine pins_bind (pins_emit (g := .and r f') ⟨internal_public hr A,internal_public hf' A⟩)
    (fun r' hr' => ?_)
  exact pins_pure (show bothInternal (l',r') from ⟨hl',hr'⟩)

private theorem stepZero_pins {I : Type} {S : I → Prop} (p : Pins I n k) (ha : ∀ y, S (p.address y))
    (rows : Fin (2^k) → Finset (Fin n × Bool)) (i : Fin n)
    (a b r : Register I) (ha' : internal a) (hb : internal b) (hr : internal r) :
    PinSafe (blockPins S p i) (stepZero p rows i a b r) allInternal := by
  let A := blockPins S p i
  have hs (s : Bool) : A (p.selector i s) := .inr ⟨s,rfl⟩
  unfold stepZero
  refine pins_bind (pins_emit (A := A) (g := .and (.inl (p.selector i true))
    (.inl (p.selector i false))) ⟨hs true,hs false⟩) (fun xy hxy => ?_)
  refine pins_bind (pins_emit (g := .and xy b) ⟨internal_public hxy A,internal_public hb A⟩)
    (fun x hx => ?_)
  refine pins_bind (pins_emit (g := .xor x a) ⟨internal_public hx A,internal_public ha' A⟩)
    (fun b' hb' => ?_)
  refine pins_bind (pins_emit (g := .and xy a) ⟨internal_public hxy A,internal_public ha' A⟩)
    (fun a' hₐ => ?_)
  refine pins_bind (failure_pins p (fun y => Or.inl (ha y)) rows i hs) (fun f hf => ?_)
  refine pins_bind (pins_emit (g := .and r f) ⟨internal_public hr A,internal_public hf A⟩)
    (fun r' hr' => ?_)
  exact pins_pure (show allInternal (a',b',r') from ⟨hₐ,hb',hr'⟩)

theorem scanOne_phases {I : Type} {S : I → Prop} (p : Pins I n k) (ha : ∀ y, S (p.address y))
    (rows : Fin (2^k) → Finset (Fin n × Bool)) (is : List (Fin n))
    (l r : Register I) (hl : internal l) (hr : internal r) :
    PhaseSafe (is.map (blockPins S p)) (scanOne p rows is l r) bothInternal := by
  induction is generalizing l r with
  | nil => exact phases_pure (show bothInternal (l,r) from ⟨hl,hr⟩)
  | cons i is ih =>
    have hp := phases_bind (.of_pins (stepOne_pins p ha rows i l r hl hr))
      (Bs := is.map (blockPins S p))
      (q := fun x => scanOne p rows is x.1 x.2) (fun x hx => ih x.1 x.2 hx.1 hx.2)
    exact hp

theorem scanZero_phases {I : Type} {S : I → Prop} (p : Pins I n k) (ha : ∀ y, S (p.address y))
    (rows : Fin (2^k) → Finset (Fin n × Bool)) (is : List (Fin n))
    (a b r : Register I) (hₐ : internal a) (hb : internal b) (hr : internal r) :
    PhaseSafe (is.map (blockPins S p)) (scanZero p rows is a b r) allInternal := by
  induction is generalizing a b r with
  | nil => exact phases_pure (show allInternal (a,b,r) from ⟨hₐ,hb,hr⟩)
  | cons i is ih =>
    have hp := phases_bind (.of_pins (stepZero_pins p ha rows i a b r hₐ hb hr))
      (Bs := is.map (blockPins S p))
      (q := fun x => scanZero p rows is x.1 x.2.1 x.2.2)
      (fun x hx => ih x.1 x.2.1 x.2.2 hx.1 hx.2.1 hx.2.2)
    exact hp

end WidthPaper.FinalEmitter
