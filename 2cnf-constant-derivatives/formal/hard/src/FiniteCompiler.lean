import GateCNF
import Compose
import Mathlib.Tactic.FinCases

namespace CNFCompiler

open Finset Crown CrownCompose
open scoped BigOperators

def readBits [DecidableEq V] (U : Finset V) (i : V) : Bool := decide (i ∈ U)

@[simp] theorem trueSet_readBits [Fintype V] [DecidableEq V] (U : Finset V) :
    trueSet (readBits U) = U := by
  ext i
  simp [readBits]

@[simp] theorem readBits_trueSet [Fintype V] [DecidableEq V] (a : V → Bool) :
    readBits (trueSet a) = a := by
  funext i
  cases ha : a i <;> simp [readBits, ha]

theorem parity_labeled [Fintype B] [DecidableEq B] [DecidableEq X]
    (e : B ↪ X) (f : Finset X → Bit) (U : Finset X) :
    paritySum f (univ.map e) U = ∑ a : B → Bool, f (U ∪ (trueSet a).map e) := by
  classical
  unfold paritySum
  symm
  refine sum_bij (fun a _ => (trueSet a).map e) ?_ ?_ ?_ ?_
  · intro a _
    exact mem_powerset.mpr (map_subset_map.mpr (subset_univ _))
  · intro a _ b _ he
    have h := Finset.map_injective e he
    simpa only [readBits_trueSet] using congrArg readBits h
  · intro T hT
    let a : B → Bool := fun i => decide (e i ∈ T)
    refine ⟨a, mem_univ _, ?_⟩
    ext x
    constructor
    · intro hx
      obtain ⟨i,hi,rfl⟩ := mem_map.mp hx
      simpa [a] using hi
    · intro hx
      obtain ⟨i,_,rfl⟩ := mem_map.mp (mem_powerset.mp hT hx)
      exact mem_map.mpr ⟨i,by simp [a,hx],rfl⟩
  · intro _ _
    rfl

def sumArrow (A B : Type*) : ((A → Bool) × (B → Bool)) ≃ (A ⊕ B → Bool) where
  toFun x := Sum.elim x.1 x.2
  invFun f := (f ∘ Sum.inl, f ∘ Sum.inr)
  left_inv _ := rfl
  right_inv _ := by funext i; cases i <;> rfl

theorem sum_over_sum [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (f : (A ⊕ B → Bool) → Bit) :
    (∑ a : A ⊕ B → Bool, f a) =
      ∑ x : A → Bool, ∑ y : B → Bool, f (Sum.elim x y) := by
  rw [← (sumArrow A B).sum_comp f, Fintype.sum_prod_type]
  rfl

abbrev Auxiliary (V C : Type*) := (C ⊕ Wire V C) ⊕ Wire V C

private theorem sum_over_auxiliary [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]
    (f : (Auxiliary V C → Bool) → Bit) :
    (∑ a : Auxiliary V C → Bool, f a) =
      ∑ e : C → Bool, ∑ neg : Wire V C → Bool, ∑ eta : Wire V C → Bool,
        f (Sum.elim (Sum.elim e neg) eta) := by
  classical
  unfold Auxiliary
  rw [sum_over_sum]
  rw [sum_over_sum (fun w : (C ⊕ Wire V C → Bool) =>
    ∑ y : Wire V C → Bool, f (Sum.elim w y))]

def site : V ⊕ Auxiliary V C → Vertex V C
  | .inl v => (.inl v,0)
  | .inr (.inl (.inl c)) => (.inr c,0)
  | .inr (.inl (.inr w)) => (w,1)
  | .inr (.inr w) => (w,2)

def unsplitSite (a : Vertex V C) : V ⊕ Auxiliary V C :=
  if a.2 = 0 then a.1.elim Sum.inl (fun c => .inr (.inl (.inl c)))
  else if a.2 = 1 then .inr (.inl (.inr a.1))
  else .inr (.inr a.1)

def siteEquiv (V C : Type*) : V ⊕ Auxiliary V C ≃ Vertex V C where
  toFun := site
  invFun := unsplitSite
  left_inv a := by
    rcases a with v | ((c | w) | w) <;> rfl
  right_inv a := by
    obtain ⟨w,k⟩ := a
    fin_cases k <;> cases w <;> rfl

abbrev NetHiddenType {I : Type*} [DecidableEq I] (gates : Netlist I m) :=
  Fin m ⊕ Auxiliary (I ⊕ Fin m) (GateClauseIndex gates)

def netSites {I : Type*} [DecidableEq I] (gates : Netlist I m) :
    I ⊕ NetHiddenType gates ≃ Vertex (I ⊕ Fin m) (GateClauseIndex gates) :=
  (Equiv.sumAssoc I (Fin m) (Auxiliary (I ⊕ Fin m) (GateClauseIndex gates))).symm.trans
    (siteEquiv _ _)

def netPublic {I : Type*} [DecidableEq I] (gates : Netlist I m) :
    I ↪ Vertex (I ⊕ Fin m) (GateClauseIndex gates) :=
  Function.Embedding.inl.trans (netSites gates).toEmbedding

def netHidden {I : Type*} [DecidableEq I] (gates : Netlist I m) :
    NetHiddenType gates ↪ Vertex (I ⊕ Fin m) (GateClauseIndex gates) :=
  Function.Embedding.inr.trans (netSites gates).toEmbedding

private theorem net_split [DecidableEq I] (gates : Netlist I m)
    (vertex : Vertex (I ⊕ Fin m) (GateClauseIndex gates)) :
    (∃ i, netPublic gates i = vertex) ∨ (∃ i, netHidden gates i = vertex) := by
  let e := netSites gates
  obtain ⟨v,rfl⟩ := e.surjective vertex
  cases v with
  | inl i => exact Or.inl ⟨i,rfl⟩
  | inr i => exact Or.inr ⟨i,rfl⟩

theorem netPublic_disjoint [Fintype I] [DecidableEq I] (gates : Netlist I m) :
    Disjoint (univ.map (netPublic gates)) (univ.map (netHidden gates)) := by
  apply Finset.disjoint_left.mpr
  intro v hv hh
  obtain ⟨i,_,rfl⟩ := mem_map.mp hv
  obtain ⟨j,_,he⟩ := mem_map.mp hh
  let e := netSites gates
  exact Sum.inr_ne_inl (e.injective he)

set_option maxHeartbeats 600000 in
/-- The ordinary derivative of the generated graph over its hidden vertices is the circuit output. -/
theorem compiled_netlist_derivative [Fintype I] [DecidableEq I]
    (gates : Netlist I m) (out : I ⊕ Fin m)
    (U : Finset (Vertex (I ⊕ Fin m) (GateClauseIndex gates)))
    (hU : Disjoint (univ.map (netHidden gates)) U) :
    paritySum (truth (positiveEdges (gateCNF gates out))) (univ.map (netHidden gates)) U =
      b (Sum.elim (readBits (pull (netPublic gates) U))
        (trace gates (readBits (pull (netPublic gates) U))) out) := by
  classical
  rw [parity_labeled, sum_over_sum]
  simp_rw [sum_over_auxiliary]
  let a := readBits (pull (netPublic gates) U)
  have hset (z : Fin m → Bool) (e : GateClauseIndex gates → Bool)
      (neg eta : Wire (I ⊕ Fin m) (GateClauseIndex gates) → Bool) :
      U ∪ (trueSet (Sum.elim z (Sum.elim (Sum.elim e neg) eta))).map (netHidden gates) =
        trueSet (assign (Sum.elim (Sum.elim a z) e) neg eta) := by
    ext v
    rcases net_split gates v with ⟨i,rfl⟩ | ⟨w,rfl⟩
    · have hn : netPublic gates i ∉ (trueSet (Sum.elim z (Sum.elim (Sum.elim e neg) eta))).map (netHidden gates) :=
        fun h => disjoint_left.mp (netPublic_disjoint gates) (mem_map_of_mem _ (mem_univ i))
          ((map_subset_map.mpr (subset_univ _) : _ ⊆ univ.map (netHidden gates)) h)
      simp only [mem_union, hn, or_false, mem_trueSet]
      change netPublic gates i ∈ U ↔ a i = true
      simp [a,readBits]
    · have hn : netHidden gates w ∉ U := disjoint_left.mp hU (mem_map_of_mem _ (mem_univ w))
      simp only [mem_union, hn, false_or, mem_trueSet]
      have hm (f : Fin m ⊕ Auxiliary (I ⊕ Fin m) (GateClauseIndex gates) → Bool) :
          netHidden gates w ∈ (trueSet f).map (netHidden gates) ↔ f w = true := by simp
      rw [hm]
      rcases w with i | ((i | i) | i) <;> rfl
  simp_rw [hset]
  exact compiled_netlist_projection gates out a

end CNFCompiler
