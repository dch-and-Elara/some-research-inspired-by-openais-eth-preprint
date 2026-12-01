import ScheduleEdgeLexAll
import ScheduleBroadcastOrder

set_option autoImplicit false

namespace WidthPaper.ReductionComplete.Normalize

open Emitter FinalTail

def edgeIds (e : RawEdge) : EdgeIds := (e.1.1,e.2.1)

def edgeOfIds (p : EdgeIds) : RawEdge := ((p.1,true),(p.2,true))

theorem edgeOfIds_recover (e : RawEdge) (h : e.1.2 = true ∧ e.2.2 = true) :
    edgeOfIds (edgeIds e) = e := by
  rcases e with ⟨⟨a,s⟩,⟨b,u⟩⟩
  change s = true ∧ u = true at h
  rcases h with ⟨rfl,rfl⟩
  rfl

theorem mem_lexRow (es : List EdgeIds) (e : EdgeIds) (a b n : Nat) :
    e ∈ lexRow es a b n ↔ e ∈ es ∧ e.1 = a ∧ b ≤ e.2 ∧ e.2 < b+n := by
  unfold lexRow
  simp only [List.mem_filter,List.contains_iff_mem,List.mem_map,mem_ids]
  constructor
  · rintro ⟨⟨c,h,rfl⟩,he⟩
    exact ⟨he,rfl,h⟩
  · rintro ⟨he,h,hl,hu⟩
    exact ⟨⟨e.2,⟨hl,hu⟩,Prod.ext h.symm rfl⟩,he⟩

theorem mem_lexEdges (es : List EdgeIds) (e : EdgeIds) (a rows N : Nat) :
    e ∈ lexEdges es a rows N ↔ e ∈ es ∧ a ≤ e.1 ∧ e.1 < a+rows ∧ e.2 < N := by
  unfold lexEdges
  simp only [List.mem_flatMap,mem_lexRow,mem_ids,Nat.zero_le,true_and,Nat.zero_add]
  constructor
  · rintro ⟨i,⟨hi,hj⟩,he,rfl,h⟩
    exact ⟨he,hi,hj,h⟩
  · rintro ⟨he,hl,hu,h⟩
    exact ⟨e.1,⟨hl,hu⟩,he,rfl,h⟩

private def edgeLexLT (a b : EdgeIds) : Prop :=
  a.1 < b.1 ∨ a.1 = b.1 ∧ a.2 < b.2

private theorem lexRow_sorted (es : List EdgeIds) (a b n : Nat) :
    (lexRow es a b n).Pairwise edgeLexLT := by
  unfold lexRow ids
  apply List.Pairwise.filter
  rw [List.map_map]
  apply List.Pairwise.map _ _ List.pairwise_lt_range
  intro x y h
  exact Or.inr ⟨rfl,Nat.add_lt_add_left h b⟩

open private WidthPaper.ReductionComplete.Normalize.lexEdges_succ from ScheduleEdgeLexAll in
private theorem lexEdges_sorted (es : List EdgeIds) (a rows N : Nat) :
    (lexEdges es a rows N).Pairwise edgeLexLT := by
  induction rows generalizing a with
  | zero => exact List.Pairwise.nil
  | succ rows ih =>
    rw [WidthPaper.ReductionComplete.Normalize.lexEdges_succ,List.pairwise_append]
    refine ⟨lexRow_sorted ..,ih (a+1),?_⟩
    intro x hx y hy
    have p := (mem_lexRow ..).mp hx
    have q := (mem_lexEdges ..).mp hy
    exact Or.inl (by omega)

private theorem rawDedup_nodup (xs : List RawEdge) : xs.eraseDups.Nodup := by
  cases xs with
  | nil => simp
  | cons x xs =>
    rw [List.eraseDups_cons,List.nodup_cons]
    constructor
    · rw [mem_dedup]
      simp
    · exact rawDedup_nodup (xs.filter fun v => !(v == x))
termination_by xs.length
decreasing_by exact Nat.lt_succ_of_le (List.length_filter_le _ _)

open private WidthPaper.Emitter.positiveOrder from FunctionalEmitter

private theorem positiveOrder_iff (a b : RawEdge) :
    WidthPaper.Emitter.positiveOrder a b = true ↔ a.1.1 < b.1.1 ∨ a.1.1 = b.1.1 ∧ a.2.1 ≤ b.2.1 := by
  simp [WidthPaper.Emitter.positiveOrder]

/-- The physically enumerated edge list is precisely the stable
specification's sorted, duplicate-free list on the positive edge domain. -/
theorem lexEdges_orderedEdges (es : List RawEdge) (N : Nat)
    (positive : ∀ e ∈ es, e.1.2 = true ∧ e.2.2 = true)
    (bounded : ∀ e ∈ es, e.1.1 < N ∧ e.2.1 < N) :
    (lexEdges (es.map edgeIds) 0 N N).map edgeOfIds = orderedEdges es := by
  let xs := lexEdges (es.map edgeIds) 0 N N
  let raw := xs.map edgeOfIds
  have mem (e : RawEdge) : e ∈ raw ↔ e ∈ es := by
    change e ∈ xs.map edgeOfIds ↔ e ∈ es
    rw [List.mem_map]
    constructor
    · rintro ⟨p,hp,rfl⟩
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp ((mem_lexEdges ..).mp hp).1
      simpa only [edgeOfIds_recover a (positive a ha)] using ha
    · intro he
      have h := bounded e he
      exact ⟨edgeIds e,(mem_lexEdges ..).mpr
        ⟨List.mem_map.mpr ⟨e,he,rfl⟩,Nat.zero_le _,by simpa only [Nat.zero_add] using h.1,h.2⟩,edgeOfIds_recover e (positive e he)⟩
  have ord := lexEdges_sorted (es.map edgeIds) 0 N N
  have u : raw.Nodup := ord.map edgeOfIds (fun a b h => by
    intro eq
    have : a = b := congrArg edgeIds eq
    subst b
    rcases h with h | ⟨_,h⟩ <;> exact Nat.lt_irrefl _ h)
  have v : (orderedEdges es).Nodup := (List.mergeSort_perm es.eraseDups _).nodup_iff.mpr (rawDedup_nodup es)
  have perm : raw.Perm (orderedEdges es) := (List.perm_ext_iff_of_nodup u v).mpr
    (fun e => (mem e).trans (mem_orderedEdges e es).symm)
  refine List.Perm.eq_of_sorted (le := fun a b => WidthPaper.Emitter.positiveOrder a b = true) ?_ ?_ ?_ perm
  · intro a b ha hb hab hba
    have p := positive _ ((mem _).mp ha)
    have q := positive _ ((mem_orderedEdges ..).mp hb)
    have h := (positiveOrder_iff ..).mp hab
    have k := (positiveOrder_iff ..).mp hba
    have i : edgeIds a = edgeIds b := Prod.ext (by change a.1.1 = b.1.1; omega)
      (by change a.2.1 = b.2.1; omega)
    rw [← edgeOfIds_recover a p,← edgeOfIds_recover b q,i]
  · apply ord.map edgeOfIds
    intro a b h
    apply (positiveOrder_iff ..).mpr
    exact h.elim Or.inl (fun ⟨he,hl⟩ => Or.inr ⟨he,hl.le⟩)
  · unfold orderedEdges
    apply List.sorted_mergeSort
    · intro a b c h k
      replace h := (positiveOrder_iff ..).mp h
      replace k := (positiveOrder_iff ..).mp k
      apply (positiveOrder_iff ..).mpr
      omega
    · intro a b
      rw [Bool.or_eq_true]
      simp only [positiveOrder_iff]
      omega

theorem positiveRowsWire_of_raw (es : List RawEdge)
    (positive : ∀ e ∈ es, e.1.2 = true ∧ e.2.2 = true) :
    positiveRowsWire (es.map edgeIds) = numericCNFWire (es.map fun e => [e.1,e.2]) := by
  unfold positiveRowsWire positiveRows
  rw [List.map_map]
  congr 1
  apply List.map_congr_left
  intro e he
  have p := positive e he
  exact congrArg (fun a : RawEdge => [a.1,a.2]) (edgeOfIds_recover e p)

#print axioms lexEdges_orderedEdges
#print axioms positiveRowsWire_of_raw

end WidthPaper.ReductionComplete.Normalize

