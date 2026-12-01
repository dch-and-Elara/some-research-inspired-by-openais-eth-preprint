import Endpoints
import Mathlib.Data.Nat.Log
import Init.Data.Nat.Bitwise.Lemmas
import Mathlib.Data.List.Dedup

namespace CNFTrace

open Finset CNFCompiler

def signed {n : Nat} (l : WidthPaper.Literal n) : Int :=
  if l.sign then (l.index.val : Int) + 1 else -((l.index.val : Int) + 1)

def lexLE : List Int → List Int → Bool
  | [], _ => true
  | _ :: _, [] => false
  | a :: xs, b :: ys => if a = b then lexLE xs ys else decide (a < b)

def opposite {n : Nat} (l : WidthPaper.Literal n) : WidthPaper.Literal n :=
  ⟨l.index,!l.sign⟩

def tautological {n : Nat} (c : List (WidthPaper.Literal n)) : Bool :=
  c.any fun l => c.contains (opposite l)

def normalizeClause {n : Nat} (c : List (WidthPaper.Literal n)) : List (WidthPaper.Literal n) :=
  c.dedup.mergeSort fun a b => decide (signed a ≤ signed b)

def normalized (s : WidthPaper.SAT3) : List (List (WidthPaper.Literal s.n)) :=
  (((s.clauses.map normalizeClause).filter fun c => !tautological c).dedup).mergeSort
    fun a b => lexLE (a.map signed) (b.map signed)

@[simp] theorem mem_normalizeClause {n : Nat} (c : List (WidthPaper.Literal n))
    (l : WidthPaper.Literal n) : l ∈ normalizeClause c ↔ l ∈ c := by
  unfold normalizeClause
  rw [List.mem_mergeSort,List.mem_dedup]

theorem tautological_sat {n : Nat} (c : List (WidthPaper.Literal n))
    (h : tautological c = true) (a : Fin n → Bool) : ∃ l ∈ c, l.eval a = true := by
  obtain ⟨l,hl,ho⟩ := List.any_eq_true.mp h
  have hop : opposite l ∈ c := List.contains_iff_mem.mp ho
  by_cases he : a l.index = l.sign
  · exact ⟨l,hl,by simp [WidthPaper.Literal.eval,he]⟩
  · refine ⟨opposite l,hop,?_⟩
    cases hs : l.sign <;> cases ha : a l.index <;> simp_all [WidthPaper.Literal.eval,opposite]

@[simp] theorem mem_normalized (s : WidthPaper.SAT3) (c : List (WidthPaper.Literal s.n)) :
    c ∈ normalized s ↔ (∃ raw ∈ s.clauses, normalizeClause raw = c) ∧
      tautological c = false := by
  simp [normalized,List.mem_mergeSort,List.mem_dedup,List.mem_filter]

theorem normalized_sat (s : WidthPaper.SAT3) :
    (∃ a : Fin s.n → Bool, ∀ c ∈ normalized s, ∃ l ∈ c, l.eval a = true) ↔ s.yes := by
  constructor
  · rintro ⟨a,ha⟩
    refine ⟨a,fun c hc => ?_⟩
    by_cases ht : tautological (normalizeClause c) = true
    · obtain ⟨l,hl,he⟩ := tautological_sat _ ht a
      exact ⟨l,(mem_normalizeClause _ _).mp hl,he⟩
    · obtain ⟨l,hl,he⟩ := ha (normalizeClause c)
        ((mem_normalized _ _).mpr ⟨⟨c,hc,rfl⟩,Bool.eq_false_of_not_eq_true ht⟩)
      exact ⟨l,(mem_normalizeClause _ _).mp hl,he⟩
  · rintro ⟨a,ha⟩
    refine ⟨a,fun c hc => ?_⟩
    obtain ⟨⟨raw,hr,rfl⟩,_⟩ := (mem_normalized _ _).mp hc
    obtain ⟨l,hl,he⟩ := ha _ hr
    exact ⟨l,(mem_normalizeClause _ _).mpr hl,he⟩

theorem empty_clause_no (s : WidthPaper.SAT3) (h : [] ∈ normalized s) : ¬ s.yes := by
  intro hy
  obtain ⟨a,ha⟩ := (normalized_sat s).mpr hy
  simpa using ha [] h

theorem at_most_one_yes (s : WidthPaper.SAT3) (he : [] ∉ normalized s)
    (h : (normalized s).length ≤ 1) : s.yes := by
  apply (normalized_sat s).mp
  revert he h
  generalize normalized s = cs
  cases cs with
  | nil => simp
  | cons c rest =>
    cases rest with
    | cons a rest => simp
    | nil =>
      intro he _
      have hc : c ≠ [] := by simpa using he
      obtain ⟨l,ls,rfl⟩ := List.exists_cons_of_ne_nil hc
      have hl : l ∈ l :: ls := List.mem_cons_self
      refine ⟨fun _ => l.sign,?_⟩
      intro d hd
      have : d = l :: ls := by simpa using hd
      subst d
      exact ⟨l,hl,by simp [WidthPaper.Literal.eval]⟩

def bitSet {k : Nat} (j : Fin (2 ^ k)) : Finset (Fin k) :=
  univ.filter fun i => j.val.testBit i.val

@[simp] theorem mem_bitSet {k : Nat} (j : Fin (2^k)) (i : Fin k) :
    i ∈ bitSet j ↔ j.val.testBit i.val = true := by simp [bitSet]

theorem bitSet_inj (k : Nat) : Function.Injective (bitSet (k := k)) := by
  intro x y he
  apply Fin.ext
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < k
  · have hm := congrArg (fun z : Finset (Fin k) => (⟨i,hi⟩ : Fin k) ∈ z) he
    have hb : x.val.testBit i = true ↔ y.val.testBit i = true := by
      simpa only [mem_bitSet] using Iff.of_eq hm
    cases h₀ : x.val.testBit i <;> cases h₁ : y.val.testBit i <;> simp_all
  · have hpow : 2^k ≤ 2^i := Nat.pow_le_pow_right (by omega) (by omega)
    rw [Nat.testBit_lt_two_pow (x.isLt.trans_le hpow),
      Nat.testBit_lt_two_pow (y.isLt.trans_le hpow)]

noncomputable def addressEquiv (k : Nat) : Fin (2^k) ≃ Finset (Fin k) :=
  Equiv.ofBijective bitSet
    ⟨bitSet_inj k, (Fintype.bijective_iff_injective_and_card _).mpr
      ⟨bitSet_inj k, by simp⟩ |>.2⟩

def addressWidth (s : WidthPaper.SAT3) : Nat := Nat.clog 2 (normalized s).length

def rowIndex (s : WidthPaper.SAT3) (h : 0 < (normalized s).length)
    (j : Fin (2 ^ addressWidth s)) : Fin (normalized s).length :=
  ⟨min j.val ((normalized s).length-1), by omega⟩

theorem rowIndex_surjective (s : WidthPaper.SAT3) (h : 0 < (normalized s).length) :
    Function.Surjective (rowIndex s h) := by
  intro j
  have hcap : (normalized s).length ≤ 2 ^ addressWidth s := Nat.le_pow_clog (by decide) _
  have hle : j.val ≤ (normalized s).length-1 := by have := j.isLt; omega
  exact ⟨⟨j.val,j.isLt.trans_le hcap⟩, Fin.ext (Nat.min_eq_left hle)⟩

def rowClause (s : WidthPaper.SAT3) (h : 0 < (normalized s).length)
    (j : Fin (2 ^ addressWidth s)) : Finset (Fin s.n × Bool) :=
  (((normalized s).get (rowIndex s h j)).map fun l => (l.index,l.sign)).toFinset

noncomputable def addressed (s : WidthPaper.SAT3) (h : 0 < (normalized s).length) :
    ClauseAddress.AddressedClauses (Fin s.n) (Fin (addressWidth s)) :=
  rowClause s h ∘ (addressEquiv _).symm

theorem addressed_sat (s : WidthPaper.SAT3) (h : 0 < (normalized s).length) :
    (∃ a : Fin s.n → Bool, ∀ y, ∃ i, (i,a i) ∈ addressed s h y) ↔ s.yes := by
  rw [← normalized_sat]
  have hsur := (rowIndex_surjective s h).comp (addressEquiv (addressWidth s)).symm.surjective
  have hm (a : Fin s.n → Bool) (c : List (WidthPaper.Literal s.n)) :
      (∃ i, (i,a i) ∈ (c.map fun l => (l.index,l.sign)).toFinset) ↔
        ∃ l ∈ c, l.eval a = true := by
    simp only [List.mem_toFinset,List.mem_map,WidthPaper.Literal.eval,beq_iff_eq,Prod.mk.injEq]
    constructor
    · rintro ⟨i,l,hl,hi,hs⟩
      exact ⟨l,hl,hi ▸ hs.symm⟩
    · rintro ⟨l,hl,he⟩
      exact ⟨l.index,l,hl,rfl,he.symm⟩
  constructor
  · rintro ⟨a,ha⟩
    refine ⟨a,fun c hc => ?_⟩
    obtain ⟨j,rfl⟩ := List.mem_iff_get.mp hc
    obtain ⟨y,hy⟩ := hsur j
    have k := ha y
    change ∃ i, (i,a i) ∈
      (((normalized s).get (rowIndex s h ((addressEquiv (addressWidth s)).symm y))).map
        fun l => (l.index,l.sign)).toFinset at k
    change rowIndex s h ((addressEquiv (addressWidth s)).symm y) = j at hy
    rw [hy] at k
    exact (hm a _).mp k
  · rintro ⟨a,ha⟩
    exact ⟨a,fun y => (hm a _).mpr (ha _ (List.get_mem _ _))⟩

end CNFTrace
