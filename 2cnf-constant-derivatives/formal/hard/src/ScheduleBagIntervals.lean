import ScheduleTruthRows
import TriangleLayout

set_option autoImplicit false

namespace WidthPaper.ReductionComplete.Normalize

open Emitter

open private WidthPaper.Emitter.hits WidthPaper.Emitter.fallback
  WidthPaper.Emitter.clauseTime from TriangleLayout

/-- Two scans, one on each side of the current time, suffice for a
contiguous interval bag. Unused wires have their own fallback event. -/
def wireBagTest (F : Emitter.RawCNF) (i t : Nat) : Bool :=
  let hit := fun row : List (Nat × Bool) => row.any fun p => p.1 == i
  ((F.take (t+1)).any hit && (F.drop t).any hit) ||
    (!(F.any hit) && (t == F.length+i))

private theorem occurrence_exact {w : Nat} (F : WireCNF w) (i : Fin w) (j : Fin F.length) :
    ((F.get j).map rawLiteral).any (fun p => p.1 == i.val) = true ↔
      WidthPaper.Emitter.clauseTime (w := w) j ∈ WidthPaper.Emitter.hits F i := by
  simp only [List.any_eq_true,List.mem_map,beq_iff_eq]
  constructor
  · rintro ⟨_,⟨l,hl,rfl⟩,e⟩
    apply Finset.mem_map.mpr
    refine ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩,rfl⟩
    exact List.any_eq_true.mpr ⟨l,hl,beq_iff_eq.mpr (Fin.ext e)⟩
  · intro h
    obtain ⟨q,hq,eq⟩ := Finset.mem_map.mp h
    have eq' := congrArg (fun a : Fin (F.length+w) => a.val) eq
    have same : q = j := Fin.ext eq'
    subst q
    obtain ⟨l,hl,e⟩ := List.any_eq_true.mp (Finset.mem_filter.mp hq).2
    exact ⟨_,⟨l,hl,rfl⟩,congrArg Fin.val (beq_iff_eq.mp e)⟩

private theorem range_hit {w : Nat} (F : WireCNF w) (i : Fin w)
    (P : Nat → Prop) :
    (∃ c ∈ WidthPaper.Emitter.hits F i, P c.val) ↔
      ∃ j : Fin F.length, ((F.get j).map rawLiteral).any
        (fun p => p.1 == i.val) = true ∧ P j.val := by
  constructor
  · rintro ⟨c,hc,p⟩
    obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp hc
    exact ⟨j,(occurrence_exact F i j).mpr
      (Finset.mem_map.mpr ⟨j,hj,rfl⟩),p⟩
  · rintro ⟨j,hj,h⟩
    exact ⟨WidthPaper.Emitter.clauseTime j,(occurrence_exact F i j).mp hj,h⟩

theorem wireSpan_twoHits {w : Nat} (F : WireCNF w) (i : Fin w) (t : Fin (F.length+w)) :
    (wireSpan F i).Contains t ↔
      ((∃ j : Fin F.length, ((F.get j).map rawLiteral).any
          (fun p => p.1 == i.val) = true ∧ j.val ≤ t.val) ∧
       (∃ j : Fin F.length, ((F.get j).map rawLiteral).any
          (fun p => p.1 == i.val) = true ∧ t.val ≤ j.val)) ∨
      (¬ (∃ j : Fin F.length, ((F.get j).map rawLiteral).any
          (fun p => p.1 == i.val) = true) ∧ t.val = F.length+i.val) := by
  rw [← range_hit F i (fun j => j ≤ t.val),← range_hit F i (fun j => t.val ≤ j)]
  have occurs : (∃ j : Fin F.length, ((F.get j).map rawLiteral).any
      (fun p => p.1 == i.val) = true) ↔ (WidthPaper.Emitter.hits F i).Nonempty := by
    have eq := range_hit F i (fun _ => True)
    simpa only [and_true,Finset.Nonempty] using eq.symm
  rw [occurs]
  by_cases live : (WidthPaper.Emitter.hits F i).Nonempty
  · have u : actualUses F i = WidthPaper.Emitter.hits F i := by simp [actualUses,live]
    unfold wireSpan ClosedSpan.Contains
    change (actualUses F i).min' (actualUses_nonempty F i) ≤ t ∧
      t ≤ (actualUses F i).max' (actualUses_nonempty F i) ↔ _
    simp only [live,not_true_eq_false,false_and,or_false]
    have fmin : ((actualUses F i).min' (actualUses_nonempty F i)) ∈ WidthPaper.Emitter.hits F i :=
      u ▸ (Finset.min'_mem ..)
    have fmax : ((actualUses F i).max' (actualUses_nonempty F i)) ∈ WidthPaper.Emitter.hits F i :=
      u ▸ (Finset.max'_mem ..)
    constructor
    · rintro ⟨a,b⟩
      exact ⟨⟨_,fmin,a⟩,⟨_,fmax,b⟩⟩
    · rintro ⟨⟨a,ha,ht⟩,⟨b,hb,ht'⟩⟩
      exact ⟨(Finset.min'_le _ _ (u.symm ▸ ha)).trans ht,
        ht'.trans (Finset.le_max' _ _ (u.symm ▸ hb))⟩
  · have empty : ∀ c, c ∉ WidthPaper.Emitter.hits F i := fun c hc => live ⟨c,hc⟩
    have u : actualUses F i = {WidthPaper.Emitter.fallback i} := by simp [actualUses,live]
    have left : (actualUses F i).min' (actualUses_nonempty F i) = WidthPaper.Emitter.fallback i := by
      have h : (actualUses F i).min' (actualUses_nonempty F i) ∈ ({WidthPaper.Emitter.fallback i} : Finset _) :=
        u ▸ (Finset.min'_mem ..)
      exact Finset.mem_singleton.mp h
    have right : (actualUses F i).max' (actualUses_nonempty F i) = WidthPaper.Emitter.fallback i := by
      have h : (actualUses F i).max' (actualUses_nonempty F i) ∈ ({WidthPaper.Emitter.fallback i} : Finset _) :=
        u ▸ (Finset.max'_mem ..)
      exact Finset.mem_singleton.mp h
    have neither : ¬ (∃ c ∈ WidthPaper.Emitter.hits F i, c.val ≤ t.val) := fun ⟨c,hc,_⟩ => empty c hc
    unfold wireSpan ClosedSpan.Contains
    simp only [left,right,neither,false_and,false_or,live,not_false_eq_true,true_and]
    change F.length+i.val ≤ t.val ∧ t.val ≤ F.length+i.val ↔ _
    omega

private theorem exists_get_take {A : Type} (xs : List A) (predicate : A → Bool) (n : Nat) :
    (xs.take n).any predicate = true ↔ ∃ j : Fin xs.length, predicate (xs.get j) = true ∧ j.val < n := by
  constructor
  · intro h
    obtain ⟨a,ha,yes⟩ := List.any_eq_true.mp h
    obtain ⟨j,hj,eq⟩ := List.mem_iff_getElem.mp ha
    have bounds : j < n ∧ j < xs.length := by
      rw [List.length_take,Nat.lt_min] at hj
      exact hj
    refine ⟨⟨j,bounds.2⟩,?_,bounds.1⟩
    rw [List.getElem_take] at eq
    exact (congrArg predicate eq).trans yes
  · rintro ⟨j,hj,smaller⟩
    have h : j.val < (xs.take n).length := by rw [List.length_take,Nat.lt_min]; exact ⟨smaller,j.isLt⟩
    exact List.any_eq_true.mpr ⟨_,List.getElem_mem h,by simpa only [List.getElem_take,List.get_eq_getElem] using hj⟩

private theorem exists_get_drop {A : Type} (xs : List A) (predicate : A → Bool) (n : Nat) :
    (xs.drop n).any predicate = true ↔ ∃ j : Fin xs.length, predicate (xs.get j) = true ∧ n ≤ j.val := by
  constructor
  · intro h
    obtain ⟨a,ha,yes⟩ := List.any_eq_true.mp h
    obtain ⟨j,hj,eq⟩ := List.mem_iff_getElem.mp ha
    have idx : n+j < xs.length := by rw [List.length_drop] at hj; omega
    refine ⟨⟨n+j,idx⟩,?_,Nat.le_add_right n j⟩
    rw [List.getElem_drop] at eq
    exact (congrArg predicate eq).trans yes
  · rintro ⟨j,hj,large⟩
    have h : j.val-n < (xs.drop n).length := by rw [List.length_drop]; have := j.isLt; omega
    have eq : n+(j.val-n) = j.val := by omega
    apply List.any_eq_true.mpr
    refine ⟨_,List.getElem_mem h,?_⟩
    simpa only [List.getElem_drop,List.get_eq_getElem,eq] using hj

theorem wireBagTest_exact {w : Nat} (F : WireCNF w) (i : Fin w) (t : Fin (F.length+w)) :
    wireBagTest (F.map (List.map rawLiteral)) i.val t.val = true ↔ (wireSpan F i).Contains t := by
  let R := F.map (List.map rawLiteral)
  let hit := fun row : List (Nat × Bool) => row.any fun p => p.1 == i.val
  let hs : R.length = F.length := List.length_map _
  have same (j : Fin R.length) : hit (R.get j) = hit ((F.get (Fin.cast hs j)).map rawLiteral) := by
    apply congrArg hit
    simp only [R,List.get_eq_getElem,List.getElem_map,Fin.coe_cast]
  have lift (P : Nat → Prop) :
      (∃ j : Fin R.length, hit (R.get j) = true ∧ P j.val) ↔
      ∃ j : Fin F.length, hit ((F.get j).map rawLiteral) = true ∧ P j.val := by
    constructor
    · rintro ⟨j,h,b⟩
      exact ⟨Fin.cast hs j,(same j).symm.trans h,b⟩
    · rintro ⟨j,h,b⟩
      refine ⟨Fin.cast hs.symm j,?_,b⟩
      have e : Fin.cast hs (Fin.cast hs.symm j) = j := Fin.ext rfl
      exact (same _).trans (by rw [e]; exact h)
  have all : R.any hit = true ↔ ∃ j : Fin F.length, hit ((F.get j).map rawLiteral) = true := by
    have steps : R.any hit = true ↔ ∃ j : Fin R.length, hit (R.get j) = true := by
      simp only [List.any_eq_true,List.mem_iff_get]
      constructor
      · rintro ⟨c,⟨j,rfl⟩,hc⟩
        exact ⟨j,hc⟩
      · rintro ⟨j,h⟩
        exact ⟨R.get j,⟨j,rfl⟩,h⟩
    exact steps.trans (by simpa only [and_true] using lift (fun _ => True))
  change (((R.take (t.val+1)).any hit && (R.drop t.val).any hit) ||
    (!(R.any hit) && (t.val == R.length+i.val))) = true ↔ _
  rw [wireSpan_twoHits]
  simp only [Bool.or_eq_true,Bool.and_eq_true,exists_get_take,exists_get_drop,
    Bool.not_eq_true',beq_iff_eq,Nat.lt_succ_iff,hs]
  have none : R.any hit = false ↔ ¬ ∃ j : Fin F.length, hit ((F.get j).map rawLiteral) = true := by
    rw [← Bool.not_eq_true]
    exact not_congr all
  rw [lift (fun j => j ≤ t.val),lift (fun j => t.val ≤ j),none]

#print axioms wireSpan_twoHits
#print axioms wireBagTest_exact

end WidthPaper.ReductionComplete.Normalize



