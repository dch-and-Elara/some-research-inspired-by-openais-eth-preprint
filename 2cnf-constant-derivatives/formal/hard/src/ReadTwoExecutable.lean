import ReadTwoEvent
import Mathlib.Data.List.Dedup

namespace WidthPaper.ReadTwo

/-- A constructive presentation of the same finite transitions as the
mathematical DP. Table equality is the finite function equality on eight rows. -/
def executableTransitions (e : Event) (s : Key) : List (Key × Nat) :=
  match e with
  | .introduce j => [((s.1.image (fun t => slice t j false), s.2), 0)]
  | .clause f => [((s.1.image (fun t a => t a && f a), s.2), 0)]
  | .forget j =>
    [((s.1.image (fun t => slice t j false) ∪ s.1.image (fun t => slice t j true), s.2), 0),
      ((s.1.image (fun t => sumOut t j), true), 1)]

theorem executableTransitions_eq (e : Event) (s : Key) :
    executableTransitions e s = transitions e s := by
  cases e <;> rfl

def executableExpand (e : Event) (xs : Frontier) : Frontier :=
  xs.flatMap fun (key,cost) => (executableTransitions e key).map fun (k,d) => (k,cost+d)

theorem executableExpand_eq (e : Event) (xs : Frontier) :
    executableExpand e xs = expand e xs := by
  simp only [executableExpand, expand, executableTransitions_eq]

def executableCosts (xs : Frontier) (key : Key) : List Nat :=
  xs.filterMap fun (k,c) => if k = key then some c else none

theorem executableCosts_eq (xs : Frontier) (key : Key) :
    executableCosts xs key = costs xs key := by
  rfl

/-- Scan only the keys present in this event's candidates. -/
def executableCompress (xs : Frontier) : Frontier :=
  (xs.map Prod.fst).dedup.filterMap fun k =>
    ((executableCosts xs k).min?).map fun c => (k,c)

theorem executable_mem_compress {xs : Frontier} {key : Key} {c : Nat} :
    (key,c) ∈ executableCompress xs ↔ (costs xs key).min? = some c := by
  simp only [executableCompress, executableCosts_eq]
  constructor
  · intro h
    obtain ⟨k,_,hk⟩ := List.mem_filterMap.mp h
    cases he : (costs xs k).min? <;> simp_all
  · intro h
    have hc : (key,c) ∈ xs := mem_costs.mp (List.min?_mem h)
    refine List.mem_filterMap.mpr ⟨key,?_ ,by simp [h]⟩
    exact List.mem_dedup.mpr (List.mem_map.mpr ⟨(key,c),hc,rfl⟩)

theorem executable_affordable_compress (xs : Frontier) (key : Key) (k : Nat) :
    Affordable (executableCompress xs) key k ↔ Affordable xs key k := by
  have h (c : Nat) : ((key,c) ∈ executableCompress xs) ↔ ((key,c) ∈ compress xs) :=
    executable_mem_compress.trans mem_compress.symm
  exact (by simpa only [Affordable,h] using (affordable_compress xs key k))

def executableRun : List Event → Frontier → Frontier
  | [], xs => xs
  | e :: es, xs => executableRun es (executableCompress (executableExpand e xs))

theorem executableRun_affordable (es : List Event) (xs ys : Frontier)
    (h : ∀ key k, Affordable xs key k ↔ Affordable ys key k) (key : Key) (k : Nat) :
    Affordable (executableRun es xs) key k ↔ Affordable (run es ys) key k := by
  induction es generalizing xs ys with
  | nil => exact h key k
  | cons e es ih =>
    apply ih
    intro label budget
    simp only [executable_affordable_compress, executableExpand_eq, affordable_compress,
      affordable_expand, h]

def executableKey (target nonempty : Bool) : Key :=
  ({fun _ => target},nonempty)

theorem executableKey_eq (target nonempty : Bool) :
    executableKey target nonempty = singletonState target nonempty := by
  rfl

def executableInitial : Frontier := [(executableKey true false,0)]

def executableAccept (es : List Event) (target : Bool) (budget : Nat) : Bool :=
  (executableRun es executableInitial).any fun (key,c) =>
    decide (key = executableKey target true ∧ c ≤ budget)

theorem executableAccept_spec (es : List Event) (target : Bool) (budget : Nat) :
    executableAccept es target budget = true ↔ Affordable (run es initial)
      (singletonState target true) budget := by
  simp only [executableAccept, List.any_eq_true, decide_eq_true_eq]
  have hx : executableInitial = initial := by simp [executableInitial, initial, executableKey_eq]
  have hb := executableRun_affordable es executableInitial initial
    (fun key k => by rw [hx]) (executableKey target true) budget
  rw [executableKey_eq] at hb ⊢
  refine Iff.trans ?_ hb
  constructor
  · rintro ⟨⟨key,c⟩,hm,rfl,hk⟩
    exact ⟨c,hm,hk⟩
  · rintro ⟨c,hc,hk⟩
    exact ⟨(_,c),hc,rfl,hk⟩

#print axioms executableAccept_spec

end WidthPaper.ReadTwo

