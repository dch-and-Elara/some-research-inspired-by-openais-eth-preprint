import AddressMinterms
import Mathlib.Tactic.Ring

namespace CNFTrace

open Finset Crown CNFCompiler
open scoped BigOperators

def productOf (f : α → Bit) (xs : List α) : Bit := (xs.map f).prod

def omission (f : α → Bit) : List α → Bit
  | [] => 0
  | a :: xs => productOf f xs + f a * omission f xs

def oneFactor (a : I → Bool) (p : Pins I n k) (i : Fin n) : Bit :=
  sel a p i true + sel a p i false

def pairFactor (a : I → Bool) (p : Pins I n k) (i : Fin n) : Bit :=
  sel a p i true * sel a p i false

def PairAt (a : I → Bool) (z : List Bool) (regs : Register I × Register I) (vs : Bit × Bit) : Prop :=
  BitAt a z regs.1 vs.1 ∧ BitAt a z regs.2 vs.2

def TripleAt (a : I → Bool) (z : List Bool) (regs : Register I × Register I × Register I)
    (vs : Bit × Bit × Bit) : Prop :=
  BitAt a z regs.1 vs.1 ∧ BitAt a z regs.2.1 vs.2.1 ∧ BitAt a z regs.2.2 vs.2.2

theorem scanOne_sim [DecidableEq I] (a : I → Bool) (p : Pins I n k)
    (rows : Fin (2^k) → Finset (Fin n × Bool)) (xs : List (Fin n))
    {z : List Bool} {l r : Register I} {L R : Bit} (hl : BitAt a z l L) (hr : BitAt a z r R) :
    Simulation a z (scanOne p rows xs l r)
      (L * productOf (oneFactor a p) xs, R * productOf (factorValue a p rows) xs)
      (PairAt a) := by
  induction xs generalizing z l r L R with
  | nil =>
    simp only [scanOne,productOf,List.map_nil,List.prod_nil,mul_one]
    exact sim_pure fun _ he => ⟨hl.mono he,hr.mono he⟩
  | cons i xs ih =>
    unfold scanOne
    refine sim_bind (sim_xor (bitAt_input a z (p.selector i true))
      (bitAt_input a z (p.selector i false))) ?_
    intro u f hu hf
    refine sim_bind (sim_and (hl.mono hu) hf) ?_
    intro v l' hv hl'
    refine sim_bind (failureFactor_sim a v p rows i) ?_
    intro w g hw hg
    refine sim_bind (sim_and (hr.mono (hu.trans (hv.trans hw))) hg) ?_
    intro x r' hx hr'
    simpa [productOf,oneFactor,sel,mul_assoc] using ih (hl'.mono (hw.trans hx)) hr'

theorem scanZero_sim [DecidableEq I] (a : I → Bool) (p : Pins I n k)
    (rows : Fin (2^k) → Finset (Fin n × Bool)) (xs : List (Fin n))
    {z : List Bool} {prod omitted r : Register I} {P T R : Bit}
    (hp : BitAt a z prod P) (ht : BitAt a z omitted T) (hr : BitAt a z r R) :
    Simulation a z (scanZero p rows xs prod omitted r)
      (P * productOf (pairFactor a p) xs,
        T * productOf (pairFactor a p) xs + P * omission (pairFactor a p) xs,
        R * productOf (factorValue a p rows) xs) (TripleAt a) := by
  induction xs generalizing z prod omitted r P T R with
  | nil =>
    simp only [scanZero,productOf,List.map_nil,List.prod_nil,omission,mul_one,mul_zero,add_zero]
    exact sim_pure fun _ he => ⟨hp.mono he,ht.mono he,hr.mono he⟩
  | cons i xs ih =>
    unfold scanZero
    have hpair := sim_and (bitAt_input a z (p.selector i true)) (bitAt_input a z (p.selector i false))
    change Simulation a z _ (pairFactor a p i) _ at hpair
    refine sim_bind hpair ?_
    intro u pair hu hpair
    refine sim_bind (sim_and hpair (ht.mono hu)) ?_
    intro v aux hv haux
    refine sim_bind (sim_xor haux (hp.mono (hu.trans hv))) ?_
    intro w omitted' hw ht'
    refine sim_bind (sim_and (hpair.mono (hv.trans hw)) (hp.mono (hu.trans (hv.trans hw)))) ?_
    intro x prod' hx hp'
    refine sim_bind (failureFactor_sim a x p rows i) ?_
    intro y fail hy hf
    refine sim_bind (sim_and (hr.mono (hu.trans (hv.trans (hw.trans (hx.trans hy))))) hf) ?_
    intro t r' hz' hr'
    have h := ih (hp'.mono (hy.trans hz')) (ht'.mono (hx.trans (hy.trans hz'))) hr'
    have hP : pairFactor a p i * P * productOf (pairFactor a p) xs =
        P * productOf (pairFactor a p) (i :: xs) := by simp [productOf]; ring
    have hT : (pairFactor a p i * T + P) * productOf (pairFactor a p) xs +
        pairFactor a p i * P * omission (pairFactor a p) xs =
        T * productOf (pairFactor a p) (i :: xs) + P * omission (pairFactor a p) (i :: xs) := by
      simp only [omission,productOf,List.map_cons,List.prod_cons]
      ring
    rw [hP,hT] at h
    simpa [productOf,mul_assoc] using h

theorem andAddress_sim [DecidableEq I] (a : I → Bool) (pin : Fin k → I) (ys : List (Fin k))
    {z : List Bool} {acc : Register I} {v : Bit} (hv : BitAt a z acc v) :
    Simulation a z (andAddress pin ys acc) (v * productOf (fun y => b (a (pin y))) ys)
      (BitAt a) := by
  induction ys generalizing z acc v with
  | nil =>
    simp only [andAddress,productOf,List.map_nil,List.prod_nil,mul_one]
    exact sim_pure fun _ hu => hv.mono hu
  | cons y ys ih =>
    unfold andAddress
    refine sim_bind (sim_and hv (bitAt_input a z (pin y))) ?_
    intro u acc' _ hv'
    simpa [productOf,mul_assoc] using ih hv'

noncomputable def valueOne (a : I → Bool) (p : Pins I n k)
    (rows : Fin (2^k) → Finset (Fin n × Bool)) : Bit :=
  productOf (oneFactor a p) (List.finRange n) + productOf (factorValue a p rows) (List.finRange n)

noncomputable def valueZero (a : I → Bool) (p : Pins I n k) (tag : I)
    (rows : Fin (2^k) → Finset (Fin n × Bool)) : Bit :=
  (omission (pairFactor a p) (List.finRange n) * b (a tag)) *
    productOf (fun j => b (a (p.address j))) (List.finRange k) +
      productOf (factorValue a p rows) (List.finRange n)

theorem programOne_sim [DecidableEq I] (a : I → Bool) (z : List Bool) (p : Pins I n k)
    (rows : Fin (2^k) → Finset (Fin n × Bool)) :
    Simulation a z (programOne p rows) (valueOne a p rows) (BitAt a) := by
  unfold programOne
  refine sim_bind (sim_one a z) ?_
  intro u l _ hl
  refine sim_bind (sim_one a u) ?_
  intro v r hv hr
  refine sim_bind (scanOne_sim a p rows _ (hl.mono hv) hr) ?_
  intro w regs _ h
  rcases regs with ⟨l',r'⟩
  change BitAt a w l' (1 * productOf (oneFactor a p) _) ∧ BitAt a w r'
    (1 * productOf (factorValue a p rows) _) at h
  simpa [valueOne] using sim_xor h.1 h.2

theorem programZero_sim [DecidableEq I] (a : I → Bool) (z : List Bool) (p : Pins I n k)
    (tag : I) (rows : Fin (2^k) → Finset (Fin n × Bool)) :
    Simulation a z (programZero p tag rows) (valueZero a p tag rows) (BitAt a) := by
  unfold programZero
  refine sim_bind (sim_one a z) ?_
  intro u _ _ _
  refine sim_bind (sim_one a u) ?_
  intro v r _ hr
  refine sim_bind (sim_one a v) ?_
  intro w p0 hw hp
  refine sim_bind (sim_zero a w) ?_
  intro x t0 hx ht
  refine sim_bind (scanZero_sim a p rows _ (hp.mono hx) ht (hr.mono (hw.trans hx))) ?_
  intro y regs _ h
  rcases regs with ⟨p',t',r'⟩
  rcases h with ⟨_,ht',hr'⟩
  refine sim_bind (sim_and ht' (bitAt_input a y tag)) ?_
  intro t tagged he htagged
  refine sim_bind (andAddress_sim a p.address (List.finRange k) htagged) ?_
  intro u' g hu hg
  simpa [valueZero] using sim_xor hg (hr'.mono (he.trans hu))

end CNFTrace
