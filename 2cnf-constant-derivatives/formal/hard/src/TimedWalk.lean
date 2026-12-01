import PortSchedule

set_option autoImplicit false
set_option linter.unusedSectionVars false

open CopyParity.CNF CNFLayout

namespace WidthPaper.SignedLift

variable {N T L s Δ : Nat} {old : List (Fin N × Fin N)}

def tickCount (N L T M : Nat) : Nat :=
  T*(M+2)*(N*(L+1)+1)

private def cell (B epoch micro : Nat) : Nat := epoch*B+micro

private theorem cell_lt {B x y u v : Nat} (ord : x<y) (bound : u<B) :
    cell B x u < cell B y v := by
  have h := Nat.mul_le_mul_right B (show x+1≤y by omega)
  rw [Nat.add_mul,Nat.one_mul] at h
  unfold cell
  omega

private theorem cell_le {B x y u v : Nat} (ord : x≤y) (micro : u≤v) :
    cell B x u ≤ cell B y v := by
  have h := Nat.mul_le_mul_right B ord
  unfold cell
  omega

private theorem cell_micro {B x u : Nat} (hu : u<B) : cell B x u % B = u := by
  rw [cell,Nat.add_mod,Nat.mul_mod_left,Nat.zero_add,Nat.mod_mod,Nat.mod_eq_of_lt hu]

variable (stride : 2 ≤ s) (fits : ∀ v, degree old v ≤ Δ) (size : L+1 = block s Δ)
variable (H : OldHosts old T)

local notation "M" => old.length
local notation "B" => (L+1)
local notation "U" => (N*B+1)
local notation "Horizon" => (tickCount N L T M)

private theorem micro_lt (v : Fin N) (j : Fin (L+1)) :
    cell (L+1) v.val j.val < N*(L+1) :=
  cell_lt (v:=0) v.isLt j.isLt

private theorem close_epoch_lt (v : Fin N) : closingEpoch H v < T*(M+2) :=
  cell_lt (v:=0) (H.last v).isLt (by omega : M+1 < M+2)

private theorem entry_epoch_lt (v : Fin N) (j : Fin (L+1)) :
    enterEpoch stride fits size H v j < T*(M+2) :=
  (enterEpoch_between stride fits size H v j).2.trans_lt (close_epoch_lt H v)

def enterTick (v : Fin N) (j : Fin (L+1)) : Fin Horizon :=
  ⟨cell U (enterEpoch stride fits size H v j) (cell B v.val j.val),
    cell_lt (v:=0) (entry_epoch_lt stride fits size H v j) ((micro_lt v j).trans (Nat.lt_succ_self _))⟩

def closeTick (v : Fin N) : Fin (T*(M+2)*(N*(L+1)+1)) :=
  ⟨cell (N*(L+1)+1) (closingEpoch H v) (N*(L+1)),
    cell_lt (v:=0) (close_epoch_lt H v) (Nat.lt_succ_self _)⟩

def edgeTick (i : Fin old.length) : Fin (T*(M+2)*(N*(L+1)+1)) :=
  ⟨cell (N*(L+1)+1) (hostEpoch H i) (N*(L+1)),
    cell_lt (v:=0) (cell_lt (v:=0) (H.host i).isLt (by have := i.isLt; omega : i.val+1 < M+2))
      (Nat.lt_succ_self _)⟩

/-- Concrete refined timeline. Fine time slots reserve one serial position for
each individual advance. The copies present are the original Walk intervals. -/
def timedWalk : Walk (Fin N) L Horizon where
  enter := enterTick stride fits size H
  close := closeTick H
  increasing := by
    intro v j k jk
    have mon := enterEpoch_monotone stride fits size H v jk.le
    rcases lt_or_eq_of_le mon with hm | hm
    · exact cell_lt hm ((micro_lt v j).trans (Nat.lt_succ_self _))
    · change cell U (enterEpoch stride fits size H v j) (cell B v.val j.val) <
        cell U (enterEpoch stride fits size H v k) (cell B v.val k.val)
      rw [hm]
      change j.val < k.val at jk
      unfold cell
      omega
  beforeClose := by
    intro v j
    exact cell_le (enterEpoch_between stride fits size H v j).2 (micro_lt v j).le
  serial := by
    intro v w j k _ _ eq
    have ve := congrArg (fun i : Fin Horizon => i.val % U) eq
    change cell U (enterEpoch stride fits size H v j) (cell B v.val j.val) % U =
        cell U (enterEpoch stride fits size H w k) (cell B w.val k.val) % U at ve
    rw [cell_micro ((micro_lt v j).trans (Nat.lt_succ_self _)),
      cell_micro ((micro_lt w k).trans (Nat.lt_succ_self _))] at ve
    rcases lt_trichotomy v.val w.val with lt | h | gt
    · exact ((Nat.ne_of_lt (cell_lt lt j.isLt)) ve).elim
    · exact Fin.ext h
    · exact ((Nat.ne_of_lt (cell_lt gt k.isLt)) ve.symm).elim

theorem port_alive_at_edge (i : Fin old.length) (a : Bool) :
    Alive (timedWalk stride fits size H) (edgeTick (s:=s) (Δ:=Δ) H i) (route old stride fits size i a) := by
  let p := route old stride fits size i a
  constructor
  · exact cell_le (port_by_host stride fits size H i a) (micro_lt p.1 p.2).le
  · unfold stop
    split
    · rename_i step
      have higher : p.2 < (⟨p.2.val+1,step.1⟩ : Fin (L+1)) := Nat.lt_succ_self _
      exact (cell_lt (later_copy_after_edge stride fits size H i a _ higher)
        (Nat.lt_succ_self _)).le
    · exact (cell_lt (host_by_close stride fits size H i a) (Nat.lt_succ_self _)).le

theorem timedWalk_ports :
    ∀ p ∈ routes old stride fits size, ∃ t,
      Alive (timedWalk stride fits size H) t p.1 ∧
      Alive (timedWalk stride fits size H) t p.2 := by
  intro p hp
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hp
  exact ⟨edgeTick (s:=s) (Δ:=Δ) H i,port_alive_at_edge stride fits size H i false,
    port_alive_at_edge stride fits size H i true⟩

/-- The old bag underlying a fine slot. -/
def oldBagIndex (t : Fin Horizon) : Fin T :=
  ⟨t.val / ((M+2)*U), (Nat.div_lt_iff_lt_mul (by positivity)).mpr
    (by simpa only [tickCount,Nat.mul_assoc] using t.isLt)⟩

def oldActive (H : OldHosts old T) (t : Fin T) : Finset (Fin N) :=
  Finset.univ.filter (fun v => H.first v ≤ t ∧ t ≤ H.last v)

theorem timedWalk_live (t : Fin Horizon) (v : Fin N)
    (start : (timedWalk stride fits size H).enter v 0 ≤ t)
    (finish : t ≤ (timedWalk stride fits size H).close v) :
    v ∈ oldActive H (oldBagIndex t) := by
  simp only [oldActive,Finset.mem_filter,Finset.mem_univ,true_and]
  change (H.first v).val ≤ (oldBagIndex t).val ∧ (oldBagIndex t).val ≤ (H.last v).val
  change cell U (enterEpoch stride fits size H v 0) (cell B v.val 0) ≤ t.val at start
  change t.val ≤ cell U (closingEpoch H v) (N*B) at finish
  have first_le : (H.first v).val*((M+2)*U) ≤ t.val := by
    simp [enterEpoch,cell,Nat.mul_assoc] at start
    omega
  have last_lt : t.val < ((H.last v).val+1)*((M+2)*U) := by
    have h : cell (M+2) (H.last v).val (M+1) < (H.last v).val*(M+2)+(M+2) := by
      simp only [cell]
      omega
    have hh := cell_lt (v:=0) h (Nat.lt_succ_self (N*B))
    simpa only [cell,closingEpoch,Nat.add_mul,Nat.one_mul,Nat.mul_assoc,Nat.add_zero]
      using (finish.trans_lt (show cell U (closingEpoch H v) (N*B) <
        ((H.last v).val+1)*((M+2)*U) by
        simpa only [cell,closingEpoch,Nat.add_mul,Nat.one_mul,Nat.mul_assoc,Nat.add_zero] using hh))
  constructor
  · exact (Nat.le_div_iff_mul_le (by positivity)).mpr first_le
  · exact Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul (by positivity)).mpr last_lt)

#print axioms timedWalk
#print axioms timedWalk_ports
#print axioms timedWalk_live
end WidthPaper.SignedLift


