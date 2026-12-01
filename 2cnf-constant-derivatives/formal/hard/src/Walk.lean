import Width
import PortCycle
import Mathlib.Data.Finset.Sum

/-! A path certificate for the actual signed clause list in PortCycle.
Time is a finite line of snapshots, refined from the supplied old path.
The certificate records endpoints of copy intervals, not output bags. -/

open Finset
open CopyParity.CNF

namespace CNFLayout

abbrev CopyVertex (V : Type*) (L : ℕ) := CycleCopy V L

def ClauseEdge {α : Type*} (F : Formula α) (u v : α) : Prop :=
  ∃ c ∈ F, c.1.1 = u ∧ c.2.1 = v

structure Walk (V : Type*) (L T : ℕ) where
  enter : V → Fin (L + 1) → Fin T
  close : V → Fin T
  increasing : ∀ v, StrictMono (enter v)
  beforeClose : ∀ v j, enter v j ≤ close v
  serial : ∀ v w j k, j ≠ 0 → k ≠ 0 → enter v j = enter w k → v = w

variable {V : Type*} {L T : ℕ}

def stop (W : Walk V L T) (v : V) (j : Fin (L + 1)) : Fin T :=
  if h : j.val + 1 < L + 1 ∧ j ≠ 0 then W.enter v ⟨j.val + 1, h.1⟩ else W.close v

def Alive (W : Walk V L T) (t : Fin T) (x : CopyVertex V L) : Prop :=
  W.enter x.1 x.2 ≤ t ∧ t ≤ stop W x.1 x.2

def Retires (W : Walk V L T) (t : Fin T) (x : CopyVertex V L) : Prop :=
  ∃ h : x.2.val + 1 < L + 1 ∧ x.2 ≠ 0, W.enter x.1 ⟨x.2.val + 1, h.1⟩ = t

theorem stop_le_close (W : Walk V L T) (v : V) (j : Fin (L + 1)) :
    stop W v j ≤ W.close v := by
  unfold stop
  split
  · exact W.beforeClose _ _
  · exact le_rfl

theorem enter_le_stop (W : Walk V L T) (v : V) (j : Fin (L + 1)) :
    W.enter v j ≤ stop W v j := by
  unfold stop
  split
  · exact (W.increasing v (by change j.val < j.val + 1; omega)).le
  · exact W.beforeClose _ _

theorem anchor_live (W : Walk V L T) (v : V) (t : Fin T) :
    Alive W t ⟨v, 0⟩ ↔ W.enter v 0 ≤ t ∧ t ≤ W.close v := by
  simp [Alive, stop]

theorem alive_group (W : Walk V L T) {t : Fin T} {x : CopyVertex V L}
    (h : Alive W t x) : W.enter x.1 0 ≤ t ∧ t ≤ W.close x.1 :=
  ⟨((W.increasing x.1).monotone (Fin.zero_le _)).trans h.1,
    h.2.trans (stop_le_close _ _ _)⟩

theorem ordered_alive_retires (W : Walk V L T) {v : V} {t : Fin T} {j k : Fin (L + 1)}
    (hj : j ≠ 0) (hjk : j < k) (ha : Alive W t ⟨v,j⟩) (hb : Alive W t ⟨v,k⟩) :
    Retires W t ⟨v,j⟩ ∧ j.val + 1 = k.val := by
  have h : j.val + 1 < L + 1 ∧ j ≠ 0 := ⟨by have := k.isLt; have := hjk; omega, hj⟩
  have hh : t ≤ W.enter v ⟨j.val + 1, h.1⟩ := by
    simpa only [stop, dif_pos h] using ha.2
  have hk : (⟨j.val + 1,h.1⟩ : Fin (L + 1)) ≤ k := by
    change j.val + 1 ≤ k.val
    exact hjk
  have he := le_antisymm (hb.1.trans hh) ((W.increasing v).monotone hk)
  have hv := congrArg Fin.val ((W.increasing v).injective he)
  exact ⟨⟨h, le_antisymm ((W.increasing v).monotone hk |>.trans hb.1) hh⟩, hv.symm⟩

variable [Fintype V]

noncomputable def copyBags (W : Walk V L T) (t : Fin T) : Finset (CopyVertex V L) := by
  classical
  exact univ.filter (Alive W t)

@[simp] theorem mem_copyBags {W : Walk V L T} {t : Fin T} {x : CopyVertex V L} :
    x ∈ copyBags W t ↔ Alive W t x := by
  classical
  simp [copyBags]

/-- Consecutive implication endpoints co-occur at the introduction of the
successor. The last implication co-occurs with the anchor at close time. -/
theorem cycle_edges_covered (W : Walk V L T) (v : V) :
    ∀ u w, ClauseEdge (groupCycle (L := L) v) u w →
      ∃ t, u ∈ copyBags W t ∧ w ∈ copyBags W t := by
  rintro u w ⟨c,hc,rfl,rfl⟩
  rw [groupCycle, List.mem_append] at hc
  rcases hc with hc | hc
  · obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hc
    refine ⟨W.enter v j.succ, (mem_copyBags).mpr ⟨?_,?_⟩,
      (mem_copyBags).mpr ⟨le_rfl, enter_le_stop W _ _⟩⟩
    · exact (W.increasing v (by change j.val < j.val + 1; omega)).le
    · change W.enter v j.succ ≤ stop W v j.castSucc
      by_cases hz : j.castSucc = 0
      · simpa only [stop, hz, ne_eq, not_true_eq_false, and_false, dif_neg] using W.beforeClose v j.succ
      · have hh : j.castSucc.val + 1 < L + 1 ∧ j.castSucc ≠ 0 := ⟨by have := j.isLt; change j.val + 1 < L + 1; omega, hz⟩
        simp only [stop, dif_pos hh]
        exact le_rfl
  · have he := List.mem_singleton.mp hc
    subst c
    refine ⟨W.close v, (mem_copyBags).mpr ⟨W.beforeClose _ _,?_⟩, (anchor_live W v _).mpr ⟨W.beforeClose _ _, le_rfl⟩ |> (mem_copyBags).mpr⟩
    simp [implicationClause, stop]

/-- The edge witnesses for positive clauses are precisely the snapshots at
which their two selected ports are present. All other edges are cycle edges. -/
theorem port_path (W : Walk V L T) (ports : List (PortEdge V L))
    (hports : ∀ e ∈ ports, ∃ t, Alive W t e.1 ∧ Alive W t e.2) :
    TwoCNFWidth.Covers (ClauseEdge (portCycleFormula ports)) (copyBags W) := by
  constructor
  · intro x
    exact ⟨W.enter x.1 x.2, (mem_copyBags).mpr ⟨le_rfl, enter_le_stop _ _ _⟩⟩
  · rintro u w ⟨c,hc,rfl,rfl⟩
    rw [portCycleFormula, List.mem_append] at hc
    rcases hc with hp | hcycle
    · obtain ⟨e,he,rfl⟩ := List.mem_map.mp hp
      obtain ⟨t,h1,h2⟩ := hports e he
      exact ⟨t,(mem_copyBags).mpr h1,(mem_copyBags).mpr h2⟩
    · obtain ⟨v,_,hv⟩ := List.mem_flatMap.mp hcycle
      exact cycle_edges_covered W v _ _ ⟨c,hv,rfl,rfl⟩
  · intro x i j k hij hjk hi hk
    exact (mem_copyBags).mpr ⟨(((mem_copyBags).mp hi).1).trans hij, hjk.trans ((mem_copyBags).mp hk).2⟩

/-- One anchor and one current copy per active group, plus a single global
transient slot for the copy being retired. -/
theorem port_bag_card (W : Walk V L T) (t : Fin T) (active : Finset V)
    (hactive : ∀ v, W.enter v 0 ≤ t → t ≤ W.close v → v ∈ active) :
    (copyBags W t).card ≤ 2 * active.card + 1 := by
  classical
  let code : CopyVertex V L → (V ⊕ V) ⊕ Unit := fun x =>
    if x.2 = 0 then .inl (.inl x.1)
    else if Retires W t x then .inr () else .inl (.inr x.1)
  let target : Finset ((V ⊕ V) ⊕ Unit) := (active.disjSum active).disjSum univ
  have hm : Set.MapsTo code (copyBags W t : Set (CopyVertex V L)) target := by
    intro x hx
    have h := alive_group W ((mem_copyBags).mp hx)
    have hmem := hactive x.1 h.1 h.2
    by_cases hh : x.2 = 0
    · simp [target, code, hh, hmem]
    · by_cases hr : Retires W t x <;> simp [code, target, hh, hr, hmem]
  have hin : Set.InjOn code (copyBags W t : Set (CopyVertex V L)) := by
    intro x hx y hy he
    rcases x with ⟨v,j⟩
    rcases y with ⟨w,k⟩
    have hj := (mem_copyBags).mp hx
    have hk := (mem_copyBags).mp hy
    by_cases hja : j = 0 <;> by_cases hka : k = 0
    · subst j
      subst k
      have hv : v = w := by simpa [code] using he
      subst w
      rfl
    · by_cases hr : Retires W t (⟨w,k⟩ : CopyVertex V L) <;> simp [code,hja,hka,hr] at he
    · by_cases hr : Retires W t (⟨v,j⟩ : CopyVertex V L) <;> simp [code,hja,hka,hr] at he
    · by_cases hrj : Retires W t (⟨v,j⟩ : CopyVertex V L) <;>
        by_cases hrk : Retires W t (⟨w,k⟩ : CopyVertex V L)
      · obtain ⟨hj', htj⟩ := hrj
        obtain ⟨hk', htk⟩ := hrk
        have hnv : (⟨j.val+1,hj'.1⟩ : Fin (L+1)) ≠ 0 := by intro h; have := congrArg Fin.val h; simp at this
        have hnw : (⟨k.val+1,hk'.1⟩ : Fin (L+1)) ≠ 0 := by intro h; have := congrArg Fin.val h; simp at this
        have hv := W.serial _ _ _ _ hnv hnw (htj.trans htk.symm)
        change v = w at hv
        subst w
        have hh := congrArg Fin.val ((W.increasing v).injective (htj.trans htk.symm))
        obtain rfl : j = k := Fin.ext (by simpa using hh)
        rfl
      · simp [code,hja,hka,hrj,hrk] at he
      · simp [code,hja,hka,hrj,hrk] at he
      · have hv : v = w := by simpa [code,hja,hka,hrj,hrk] using he
        subst w
        rcases lt_trichotomy j k with hlt | rfl | hgt
        · exact (hrj (ordered_alive_retires W hja hlt hj hk).1).elim
        · rfl
        · exact (hrk (ordered_alive_retires W hka hgt hk hj).1).elim
  have h := card_le_card_of_injOn code hm hin
  simpa [target, card_disjSum, two_mul] using h

end CNFLayout

