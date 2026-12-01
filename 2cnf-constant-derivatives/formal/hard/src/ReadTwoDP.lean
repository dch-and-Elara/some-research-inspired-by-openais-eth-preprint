import BinarySAT
import Mathlib.Data.Fintype.Powerset

namespace WidthPaper.ReadTwo

/-- Three physical slots suffice on a width-two path. An unused slot is
represented by a table that ignores its value. -/
abbrev Row := Fin 3 → Bool
abbrev Table := Row → Bool
abbrev Family := Finset Table
abbrev Key := Family × Bool
abbrev Frontier := List (Key × Nat)

def slice (t : Table) (slot : Fin 3) (bit : Bool) : Table :=
  fun a => t (Function.update a slot bit)

def sumOut (t : Table) (slot : Fin 3) : Table :=
  fun a => Bool.xor (slice t slot false a) (slice t slot true a)

inductive Event
  | introduce (slot : Fin 3)
  | clause (factor : Table)
  | forget (slot : Fin 3)

noncomputable def transitions (e : Event) (s : Key) : List (Key × Nat) := by
  classical
  exact match e with
  | .introduce j => [((s.1.image (fun t => slice t j false), s.2), 0)]
  | .clause f => [((s.1.image (fun t a => t a && f a), s.2), 0)]
  | .forget j =>
    [((s.1.image (fun t => slice t j false) ∪ s.1.image (fun t => slice t j true), s.2), 0),
      ((s.1.image (fun t => sumOut t j), true), 1)]

def Affordable (xs : Frontier) (key : Key) (budget : Nat) : Prop :=
  ∃ cost, (key,cost) ∈ xs ∧ cost ≤ budget

noncomputable def costs (xs : Frontier) (key : Key) : List Nat := by
  classical
  exact xs.filterMap fun (k,c) => if k = key then some c else none

theorem mem_costs {xs : Frontier} {key : Key} {c : Nat} :
    c ∈ costs xs key ↔ (key,c) ∈ xs := by
  classical
  unfold costs
  constructor
  · intro h
    obtain ⟨⟨k,d⟩,hd,hc⟩ := List.mem_filterMap.mp h
    by_cases hk : k = key
    · subst k
      simp at hc
      simpa [hc] using hd
    · simp [hk] at hc
  · intro h
    exact List.mem_filterMap.mpr ⟨(key,c),h,by simp⟩

/-- Keep the minimum cost for every reachable exact response state. -/
noncomputable def compress (xs : Frontier) : Frontier := by
  classical
  exact (Finset.univ : Finset Key).toList.filterMap fun k =>
    ((costs xs k).min?).map fun c => (k,c)

theorem mem_compress {xs : Frontier} {key : Key} {c : Nat} :
    (key,c) ∈ compress xs ↔ (costs xs key).min? = some c := by
  classical
  unfold compress
  constructor
  · intro h
    obtain ⟨k,_,hk⟩ := List.mem_filterMap.mp h
    cases hcost : (costs xs k).min? <;> simp_all
  · intro h
    exact List.mem_filterMap.mpr ⟨key,by simp,by simp [h]⟩

theorem affordable_compress (xs : Frontier) (key : Key) (k : Nat) :
    Affordable (compress xs) key k ↔ Affordable xs key k := by
  constructor
  · rintro ⟨c,hc,hk⟩
    exact ⟨c,mem_costs.mp (List.min?_mem (mem_compress.mp hc)),hk⟩
  · rintro ⟨c,hc,hk⟩
    have hmem := mem_costs.mpr hc
    obtain ⟨d,hd⟩ := Option.isSome_iff_exists.mp (List.isSome_min?_of_mem hmem)
    exact ⟨d,mem_compress.mpr hd,((List.min?_eq_some_iff.mp hd).2 c hmem).trans hk⟩

noncomputable def expand (e : Event) (xs : Frontier) : Frontier :=
  xs.flatMap fun (key,cost) => (transitions e key).map fun (k,d) => (k,cost + d)

theorem affordable_expand (e : Event) (xs : Frontier) (key : Key) (k : Nat) :
    Affordable (expand e xs) key k ↔
      ∃ source delta, (key,delta) ∈ transitions e source ∧ delta ≤ k ∧
        Affordable xs source (k - delta) := by
  constructor
  · rintro ⟨c,hc,hk⟩
    obtain ⟨⟨source,cost⟩,hs,ht⟩ := List.mem_flatMap.mp hc
    obtain ⟨⟨dest,delta⟩,hd,he⟩ := List.mem_map.mp ht
    change (dest,cost+delta) = (key,c) at he
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl,rfl⟩ := he
    exact ⟨source,delta,hd,by omega,⟨cost,hs,by omega⟩⟩
  · rintro ⟨source,delta,ht,hdelta,c,hs,hk⟩
    exact ⟨c+delta, List.mem_flatMap.mpr ⟨_,hs,List.mem_map.mpr ⟨_,ht,rfl⟩⟩, by omega⟩

noncomputable def run : List Event → Frontier → Frontier
  | [], xs => xs
  | e :: es, xs => run es (compress (expand e xs))

noncomputable def exhaustive : List Event → Frontier → Frontier
  | [], xs => xs
  | e :: es, xs => exhaustive es (expand e xs)

theorem run_preserves_thresholds (evs : List Event) (xs ys : Frontier)
    (h : ∀ key k, Affordable xs key k ↔ Affordable ys key k) (key : Key) (k : Nat) :
    Affordable (run evs xs) key k ↔ Affordable (exhaustive evs ys) key k := by
  induction evs generalizing xs ys with
  | nil => exact h _ _
  | cons e es ih =>
    apply ih
    intro label budget
    simp only [affordable_compress,affordable_expand,h]

noncomputable def singletonState (t : Bool) (selected : Bool) : Key :=
  ({fun _ => t},selected)

noncomputable def initial : Frontier := [(singletonState true false,0)]

/-- Every budget decision of the minimum-cost DP equals the unrestricted
history search, with the nonempty-certificate bit on at the root. -/
theorem dp_decision_iff (evs : List Event) (target : Bool) (budget : Nat) :
    Affordable (run evs initial) (singletonState target true) budget ↔
    Affordable (exhaustive evs initial) (singletonState target true) budget :=
  run_preserves_thresholds evs initial initial (fun _ _ => Iff.rfl) _ _

theorem key_count : Fintype.card Key = 2^(2^8) * 2 := by
  change Fintype.card (Family × Bool) = _
  have hRow : Fintype.card Row = 8 := by simp [Row]
  have hTable : Fintype.card Table = 2^8 := by
    change Fintype.card (Row → Bool) = _
    rw [Fintype.card_fun, Fintype.card_bool, hRow]
  rw [Fintype.card_prod, Fintype.card_finset, hTable, Fintype.card_bool]

theorem compress_length (xs : Frontier) : (compress xs).length ≤ 2^(2^8)*2 := by
  classical
  unfold compress
  refine (List.length_filterMap_le _ _).trans ?_
  rw [Finset.length_toList, Finset.card_univ, key_count]

theorem one_event_expansion_length (e : Event) (xs : Frontier) :
    (expand e xs).length ≤ 2*xs.length := by
  induction xs with
  | nil => simp [expand]
  | cons x xs ih =>
    have hx : (transitions e x.1).length ≤ 2 := by cases e <;> simp [transitions]
    simp only [expand, List.flatMap_cons, List.length_append, List.length_map, List.length_cons] at *
    omega

end WidthPaper.ReadTwo
