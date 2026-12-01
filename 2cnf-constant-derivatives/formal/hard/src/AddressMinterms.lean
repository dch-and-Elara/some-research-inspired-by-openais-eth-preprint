import AddressSchedule
import ScheduleTrace

namespace CNFTrace

open CNFCompiler Crown Finset
open scoped BigOperators

def selected (a : I → Bool) (pin : I) (want : Bool) : Bit := b (a pin == want)

theorem selectBit_sim [DecidableEq I] (a : I → Bool) (z : List Bool) (pin : I) (want : Bool) :
    Simulation a z (selectBit pin want) (selected a pin want) (BitAt a) := by
  cases want
  · have he : selected a pin false = 1 + b (a pin) := by
      unfold selected
      cases a pin <;> decide
    rw [he]
    exact sim_not (bitAt_input a z pin)
  · apply sim_pure
    intro u _
    have he : selected a pin true = b (a pin) := by simp [selected]
    rw [he]
    exact bitAt_input a u pin

def matchValue (a : I → Bool) (pin : Fin k → I) (j : Fin (2^k))
    (ys : List (Fin k)) : Bit :=
  b (ys.all fun i => a (pin i) == j.val.testBit i.val)

theorem addressAnd_sim [DecidableEq I] (a : I → Bool) (pin : Fin k → I) (j : Fin (2^k))
    (ys : List (Fin k)) {z : List Bool} {acc : Register I} {v : Bit} (hv : BitAt a z acc v) :
    Simulation a z (addressAnd pin j ys acc) (v * matchValue a pin j ys) (BitAt a) := by
  induction ys generalizing z acc v with
  | nil =>
    simp only [addressAnd,matchValue,List.all_nil,show b true = 1 from rfl,mul_one]
    exact sim_pure fun u hu => hv.mono hu
  | cons y ys ih =>
    unfold addressAnd
    refine sim_bind (selectBit_sim a z (pin y) (j.val.testBit y.val)) ?_
    intro u sel hu hs
    refine sim_bind (sim_and (hv.mono hu) hs) ?_
    intro u' acc' _ hv'
    simpa [matchValue,List.all_cons,b_and,mul_assoc,selected] using ih hv'

theorem addressEq_sim [DecidableEq I] (a : I → Bool) (z : List Bool)
    (pin : Fin k → I) (j : Fin (2^k)) :
    Simulation a z (addressEq pin j) (matchValue a pin j (List.finRange k)) (BitAt a) := by
  unfold addressEq
  refine sim_bind (sim_one a z) ?_
  intro u acc _ hv
  simpa only [one_mul] using addressAnd_sim a pin j (List.finRange k) hv

def rowSum (a : I → Bool) (pin : Fin k → I) (js : List (Fin (2^k))) : Bit :=
  (js.map fun j => matchValue a pin j (List.finRange k)).sum

theorem xorRows_sim [DecidableEq I] (a : I → Bool) (pin : Fin k → I)
    (js : List (Fin (2^k))) {z : List Bool} {acc : Register I} {v : Bit} (hv : BitAt a z acc v) :
    Simulation a z (xorRows pin js acc) (v + rowSum a pin js) (BitAt a) := by
  induction js generalizing z acc v with
  | nil =>
    simp only [xorRows,rowSum,List.map_nil,List.sum_nil,add_zero]
    exact sim_pure fun _ hu => hv.mono hu
  | cons j js ih =>
    unfold xorRows
    refine sim_bind (addressEq_sim a z pin j) ?_
    intro u eq hu he
    refine sim_bind (sim_xor (hv.mono hu) he) ?_
    intro w acc' _ hv'
    simpa [rowSum,add_assoc] using ih hv'

noncomputable def matching (a : I → Bool) (pin : Fin k → I) : Fin (2^k) :=
  (addressEquiv k).symm (trueSet (a ∘ pin))

theorem matchValue_full (a : I → Bool) (pin : Fin k → I) (j : Fin (2^k)) :
    matchValue a pin j (List.finRange k) = if j = matching a pin then 1 else 0 := by
  classical
  have hset : j = matching a pin ↔ bitSet j = trueSet (a ∘ pin) := by
    change j = (addressEquiv k).symm _ ↔ addressEquiv k j = _
    rw [(addressEquiv k).eq_symm_apply]
  have hiff : ((List.finRange k).all fun i => a (pin i) == j.val.testBit i.val) = true ↔
      j = matching a pin := by
    rw [List.all_eq_true,hset]
    constructor
    · intro h
      ext i
      have h' := h i (List.mem_finRange i)
      simp only [beq_iff_eq] at h'
      simp [mem_trueSet,Function.comp_def,h']
    · intro h i _
      have h' : j.val.testBit i.val = true ↔ a (pin i) = true := by
        rw [← mem_bitSet,h,mem_trueSet,Function.comp_def]
      cases h₁ : a (pin i) <;> cases h₂ : j.val.testBit i.val <;> simp_all
  unfold matchValue b
  simp only [hiff]

theorem rowSum_full (a : I → Bool) (pin : Fin k → I) (js : List (Fin (2^k))) (h : js.Nodup) :
    rowSum a pin js = if matching a pin ∈ js then 1 else 0 := by
  induction js with
  | nil => simp [rowSum]
  | cons j js ih =>
    obtain ⟨hn,hs⟩ := List.nodup_cons.mp h
    change matchValue a pin j (List.finRange k) + rowSum a pin js = _
    rw [matchValue_full,ih hs]
    by_cases he : j = matching a pin
    · subst j
      simp [hn]
    · simp [he,Ne.symm he]

noncomputable def excluded (a : I → Bool) (p : Pins I n k)
    (rows : Fin (2^k) → Finset (Fin n × Bool)) (i : Fin n) (v : Bool) : Bit :=
  if (i,v) ∈ rows (matching a p.address) then 0 else 1

theorem excludes_sim [DecidableEq I] (a : I → Bool) (z : List Bool) (p : Pins I n k)
    (rows : Fin (2^k) → Finset (Fin n × Bool)) (i : Fin n) (v : Bool) :
    Simulation a z (excludes p rows i v) (excluded a p rows i v) (BitAt a) := by
  unfold excludes
  refine sim_bind (sim_one a z) ?_
  intro u acc _ hv
  have h := xorRows_sim a p.address (rowHits rows i v) hv
  have hn : (rowHits rows i v).Nodup := (List.nodup_finRange _).filter _
  rw [rowSum_full _ _ _ hn] at h
  have hm : matching a p.address ∈ rowHits rows i v ↔ (i,v) ∈ rows (matching a p.address) := by
    simp [rowHits]
  rw [if_congr hm rfl rfl] at h
  by_cases hn' : (i,v) ∈ rows (matching a p.address)
  · simpa [excluded,hn',show (1 : Bit) + 1 = 0 from rfl] using h
  · simpa [excluded,hn'] using h

def sel (a : I → Bool) (p : Pins I n k) (i : Fin n) (v : Bool) : Bit :=
  b (a (p.selector i v))

noncomputable def factorValue (a : I → Bool) (p : Pins I n k)
    (rows : Fin (2^k) → Finset (Fin n × Bool)) (i : Fin n) : Bit :=
  sel a p i true * excluded a p rows i true + sel a p i false * excluded a p rows i false

theorem failureFactor_sim [DecidableEq I] (a : I → Bool) (z : List Bool) (p : Pins I n k)
    (rows : Fin (2^k) → Finset (Fin n × Bool)) (i : Fin n) :
    Simulation a z (failureFactor p rows i) (factorValue a p rows i) (BitAt a) := by
  unfold failureFactor
  refine sim_bind (excludes_sim a z p rows i true) ?_
  intro u ga _ hga
  refine sim_bind (sim_and (bitAt_input a u (p.selector i true)) hga) ?_
  intro v pa _ hpa
  refine sim_bind (excludes_sim a v p rows i false) ?_
  intro w gb hw hgb
  refine sim_bind (sim_and (bitAt_input a w (p.selector i false)) hgb) ?_
  intro x pb hx hpb
  exact sim_xor (hpa.mono (hw.trans hx)) hpb

end CNFTrace
