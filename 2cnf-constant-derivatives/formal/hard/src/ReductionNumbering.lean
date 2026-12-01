import ReductionBags
import CrownLayout

set_option autoImplicit false

open CNFTrace CNFCompiler CrownCompose

namespace WidthPaper.ReductionComplete

open FinalTail FinalEmitter Emitter

def helperNumber (a m : Nat) :
    Fin (helperIds a m).length → Nat := (helperIds a m).get

theorem helperNumber_index (a m : Nat) (i : Fin (helperIds a m).length) :
    helperNumber a m i ∈ helperIds a m := List.get_mem ..

theorem helperNumber_injective (a m : Nat) : Function.Injective (helperNumber a m) := by
  apply List.nodup_iff_injective_get.mp
  exact List.nodup_range.filter _

theorem helperNumber_range (a m v : Nat) :
    (∃ i, helperNumber a m i = v) ↔ v < a ∧ v ∉ publicIds m := by
  unfold helperNumber
  rw [← List.mem_iff_get]
  simp [helperIds]

theorem publicNumber_range (m v : Nat) :
    v ∈ publicIds m ↔ ∃ i : Fin m, v = 3*i.val := by
  simp only [publicIds,List.mem_map,List.mem_range]
  constructor
  · rintro ⟨i,hi,rfl⟩
    exact ⟨⟨i,hi⟩,rfl⟩
  · rintro ⟨i,rfl⟩
    exact ⟨i.val,i.isLt,rfl⟩

private theorem public_site_lt {m a : Nat} (h : 3*m ≤ a) (i : Fin m) :
    3*i.val < a := by have := i.isLt; omega

/-- Give the normalized vertex types the addresses actually used by the
numeric helper and public lists. -/
noncomputable def helperPublicNumber {a m : Nat} (h : 3*m ≤ a) :
    Fin (helperIds a m).length ⊕ Fin m ≃ Fin a := by
  let f : Fin (helperIds a m).length ⊕ Fin m → Fin a :=
    Sum.elim (fun i => ⟨helperNumber a m i,
      ((helperNumber_range a m _).mp ⟨i,rfl⟩).1⟩) (fun i => ⟨3*i.val,public_site_lt h i⟩)
  refine Equiv.ofBijective f ⟨?_,?_⟩
  · rintro (i|i) (j|j) eq
    · exact congrArg Sum.inl (helperNumber_injective a m (congrArg Fin.val eq))
    · have eq' : helperNumber a m i = 3*j.val := congrArg Fin.val eq
      exact False.elim (((helperNumber_range a m _).mp ⟨i,eq'⟩).2 ((publicNumber_range ..).mpr ⟨j,rfl⟩))
    · have eq' : 3*i.val = helperNumber a m j := congrArg Fin.val eq
      exact False.elim (((helperNumber_range a m _).mp ⟨j,eq'.symm⟩).2 ((publicNumber_range ..).mpr ⟨i,rfl⟩))
    · have eq' : 3*i.val = 3*j.val := congrArg Fin.val eq
      exact congrArg Sum.inr (Fin.ext (by omega))
  · intro v
    by_cases hp : v.val ∈ publicIds m
    · obtain ⟨i,hi⟩ := (publicNumber_range ..).mp hp
      exact ⟨.inr i,Fin.ext hi.symm⟩
    · obtain ⟨i,hi⟩ := (helperNumber_range ..).mpr ⟨v.isLt,hp⟩
      exact ⟨.inl i,Fin.ext hi⟩

theorem helperPublicNumber_helper {a m : Nat} (h : 3*m ≤ a)
    (i : Fin (helperIds a m).length) :
    (helperPublicNumber h (Sum.inl i)).val = helperNumber a m i := rfl

theorem helperPublicNumber_public {a m : Nat} (h : 3*m ≤ a) (i : Fin m) :
    (helperPublicNumber h (Sum.inr i)).val = 3*i.val := rfl

def paddedCount {I : Type} [Fintype I] [DecidableEq I] (c : Checked I) (m rows : Nat) :=
  3*(m+c.table.length+rows)+padCount (Fintype.card (GateHidden c))

noncomputable def paddedNumber {I : Type} [Fintype I] [DecidableEq I] (c : Checked I)
    (rank : I → Nat) (m : Nat) (hr : Function.Injective rank) (hm : ∀ i, rank i < m)
    (hc : Fintype.card I = m) {rows : Nat} (hlen : (typedRowList c).length = rows) :
    PaddedVertex c ≃ Fin (paddedCount c m rows) :=
  (Equiv.sumCongr (numericSiteNumber c rank m hr hm hc hlen) (Equiv.refl _)).trans finSumFinEquiv

theorem paddedNumber_public {I : Type} [Fintype I] [DecidableEq I] (c : Checked I)
    (rank : I → Nat) (m : Nat) (hr : Function.Injective rank) (hm : ∀ i, rank i < m)
    (hc : Fintype.card I = m) {rows : Nat} (hlen : (typedRowList c).length = rows) (i : I) :
    (paddedNumber c rank m hr hm hc hlen (rawPublic c i)).val = 3*rank i := by
  change (numericSiteNumber c rank m hr hm hc hlen (.inl (.inl i),0)).val = _
  rw [numericWireSite]
  rfl

theorem paddedNumber_pad {I : Type} [Fintype I] [DecidableEq I] (c : Checked I)
    (rank : I → Nat) (m : Nat) (hr : Function.Injective rank) (hm : ∀ i, rank i < m)
    (hc : Fintype.card I = m) {rows : Nat} (hlen : (typedRowList c).length = rows) (i : Padding c) :
    (paddedNumber c rank m hr hm hc hlen (Sum.inr i)).val = 3*(m+c.table.length+rows)+i.val := rfl

#print axioms helperPublicNumber
#print axioms paddedNumber_public
#print axioms paddedNumber_pad

end WidthPaper.ReductionComplete


