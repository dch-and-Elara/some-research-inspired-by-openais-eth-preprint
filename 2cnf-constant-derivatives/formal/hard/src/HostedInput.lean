import ScheduledSigned
import Mathlib.Data.Finset.Max
import Mathlib.Data.List.Sort

set_option autoImplicit false
set_option linter.unusedSectionVars false

open CopyParity CopyParity.CNF CNFLayout

namespace WidthPaper.SignedLift

section Hosts
variable {N T : Nat} (es : List (Fin N × Fin N)) (bags : Fin T → Finset (Fin N))
variable (cover : TwoCNFWidth.Covers (fun u v => (u,v) ∈ es) bags)

private def appearances (v : Fin N) : Finset (Fin T) :=
  Finset.univ.filter (fun t => v ∈ bags t)

include cover

private theorem appears (v : Fin N) : (appearances bags v).Nonempty := by
  obtain ⟨t,ht⟩ := cover.vertex v
  exact ⟨t,by simp [appearances,ht]⟩

private def first (v : Fin N) : Fin T := (appearances bags v).min' (appears es bags cover v)
private def last (v : Fin N) : Fin T := (appearances bags v).max' (appears es bags cover v)

private theorem interval_iff (v : Fin N) (t : Fin T) :
    v ∈ bags t ↔ first es bags cover v ≤ t ∧ t ≤ last es bags cover v := by
  constructor
  · intro ht
    have key : t ∈ appearances bags v := by simpa [appearances] using ht
    exact ⟨Finset.min'_le _ _ key, Finset.le_max' _ _ key⟩
  · rintro ⟨lo,hi⟩
    exact cover.interval v _ t _ lo hi
      (by simpa [appearances,first] using Finset.min'_mem (appearances bags v) (appears es bags cover v))
      (by simpa [appearances,last] using Finset.max'_mem (appearances bags v) (appears es bags cover v))

private def host (e : Fin N × Fin N) : Fin T :=
  max (first es bags cover e.1) (first es bags cover e.2)

/-- Stable host ordering. The per-group counters in the routing stage
are calculated on this very order. -/
def ordered : List (Fin N × Fin N) :=
  es.mergeSort fun a b => decide (host es bags cover a ≤ host es bags cover b)

theorem ordered_perm : (ordered es bags cover).Perm es :=
  List.mergeSort_perm _ _

private theorem sorted_hosts : (ordered es bags cover).Pairwise
    (fun a b => host es bags cover a ≤ host es bags cover b) := by
  unfold ordered
  have h := List.sorted_mergeSort (l := es)
    (le := fun a b => decide (host es bags cover a ≤ host es bags cover b))
    (by
      intro a b c hab hbc
      exact decide_eq_true (le_trans (of_decide_eq_true hab) (of_decide_eq_true hbc)))
    (by
      intro a b
      simpa using le_total (host es bags cover a) (host es bags cover b))
  simpa only [decide_eq_true_eq] using h

private theorem selected_host (e : Fin N × Fin N) (he : e ∈ es) :
    first es bags cover e.1 ≤ host es bags cover e ∧ host es bags cover e ≤ last es bags cover e.1 ∧
    first es bags cover e.2 ≤ host es bags cover e ∧ host es bags cover e ≤ last es bags cover e.2 := by
  obtain ⟨t,hu,hv⟩ := cover.edge _ _ he
  have h₁ := (interval_iff es bags cover _ _).mp hu
  have h₂ := (interval_iff es bags cover _ _).mp hv
  exact ⟨le_max_left _ _, (max_le h₁.1 h₂.1).trans h₁.2,
    le_max_right _ _, (max_le h₁.1 h₂.1).trans h₂.2⟩

/-- The actual finite old bags supply open/close bounds and the host of
every old edge. This construction needs only old decomposition validity. -/
def hostsFromOldBags (loopless : ∀ (e : Fin N × Fin N), e ∈ es → e.1 ≠ e.2) :
    OldHosts (ordered es bags cover) T where
  first := first es bags cover
  last := last es bags cover
  valid := fun v => Finset.min'_le_max' _ (appears es bags cover v)
  host := fun i => host es bags cover (ordered es bags cover)[i]
  ordered := by
    intro i j le
    rcases lt_or_eq_of_le le with lt | rfl
    · exact List.pairwise_iff_getElem.mp (sorted_hosts es bags cover) _ _ i.isLt j.isLt lt
    · exact le_rfl
  left := fun i =>
    let h := selected_host es bags cover (ordered es bags cover)[i]
      ((ordered_perm es bags cover).mem_iff.mp (List.getElem_mem _))
    ⟨h.1,h.2.1⟩
  right := fun i =>
    let h := selected_host es bags cover (ordered es bags cover)[i]
      ((ordered_perm es bags cover).mem_iff.mp (List.getElem_mem _))
    ⟨h.2.2.1,h.2.2.2⟩
  noLoop := fun i => loopless _
    ((ordered_perm es bags cover).mem_iff.mp (List.getElem_mem _))

theorem computed_old_bag
    (loopless : ∀ (e : Fin N × Fin N), e ∈ es → e.1 ≠ e.2) (t : Fin T) :
    oldActive (hostsFromOldBags es bags cover loopless) t = bags t := by
  ext v
  simp only [oldActive,Finset.mem_filter,Finset.mem_univ,true_and]
  exact (interval_iff es bags cover v t).symm

#print axioms ordered_perm
#print axioms hostsFromOldBags
#print axioms computed_old_bag

end Hosts
end WidthPaper.SignedLift
