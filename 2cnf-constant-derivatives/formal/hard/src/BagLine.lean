import CanonicalGateIntegration
import GraphWidth
import CompilerBags
import TriangleLayout
import EasyPipeline
import Mathlib.Data.Finset.Sort

open Finset

namespace WidthPaper.FinalEmitter

/-- A finite path layout with an explicit size bound on every bag. -/
structure BagLine {V : Type} (E : Finset (V × V)) where
  count : Nat
  bags : Fin count → Finset V
  cover : TwoCNFWidth.Covers (fun u v => (u,v) ∈ E) bags
  bagBound : Nat
  card_le : ∀ i, (bags i).card ≤ bagBound

def BagLine.rename {V W : Type} {E : Finset (V × V)} (p : BagLine E) (e : V ≃ W) :
    BagLine (CNFTrace.relabelEdges e.toEmbedding E) where
  count := p.count
  bags i := (p.bags i).map e.toEmbedding
  cover := by
    have hm (i : Fin p.count) (w : W) :
        w ∈ (p.bags i).map e.toEmbedding ↔ e.symm w ∈ p.bags i := by
      simp
    constructor
    · intro w
      obtain ⟨i,hi⟩ := p.cover.vertex (e.symm w)
      exact ⟨i,(hm i w).mpr hi⟩
    · intro x y h
      obtain ⟨i,hx,hy⟩ := p.cover.edge _ _
        ((CNFTrace.mem_relabel_equiv e E x y).mp h)
      exact ⟨i,(hm i x).mpr hx,(hm i y).mpr hy⟩
    · intro x i j k hij hjk hi hk
      exact (hm j x).mpr (p.cover.interval _ _ _ _ hij hjk
        ((hm i x).mp hi) ((hm k x).mp hk))
  bagBound := p.bagBound
  card_le i := by simpa using p.card_le i

def BagLine.restrictEdges {V : Type} {E F : Finset (V × V)} (p : BagLine E)
    (h : F ⊆ E) : BagLine F :=
  ⟨p.count,p.bags,⟨p.cover.vertex,fun _ _ he => p.cover.edge _ _ (h he),p.cover.interval⟩,
    p.bagBound,p.card_le⟩

/-- Concatenate disjoint decompositions. The cut is a real numeric index,
so a vertex is never reintroduced in the other component. -/
def BagLine.join {V W : Type} [DecidableEq V] [DecidableEq W]
    {E : Finset (V × V)} {F : Finset (W × W)} (p : BagLine E) (q : BagLine F) :
    BagLine (CNFCompiler.sumEdges E F) := by
  let b (i : Fin (p.count+q.count)) : Finset (V ⊕ W) :=
    if h : i.val < p.count then (p.bags ⟨i.val,h⟩).map Function.Embedding.inl
    else (q.bags ⟨i.val-p.count,by have := i.isLt; omega⟩).map Function.Embedding.inr
  have hl (i : Fin (p.count+q.count)) (v : V) :
      Sum.inl v ∈ b i ↔ ∃ h : i.val < p.count, v ∈ p.bags ⟨i.val,h⟩ := by
    by_cases h : i.val < p.count <;> simp [b,h]
  have hr (i : Fin (p.count+q.count)) (v : W) :
      Sum.inr v ∈ b i ↔
        ∃ h : p.count ≤ i.val, v ∈ q.bags ⟨i.val-p.count,by have := i.isLt; omega⟩ := by
    by_cases h : i.val < p.count
    · simp [b,h,show ¬ p.count ≤ i.val by omega]
    · simp [b,h,show p.count ≤ i.val by omega]
  have il (i : Fin p.count) (v : V) (hv : v ∈ p.bags i) :
      Sum.inl v ∈ b (i.castAdd q.count) := (hl _ _).mpr ⟨i.isLt,hv⟩
  have ir (i : Fin q.count) (v : W) (hv : v ∈ q.bags i) :
      Sum.inr v ∈ b (i.natAdd p.count) := by
    apply (hr _ _).mpr
    exact ⟨by simp,by simpa using hv⟩
  refine ⟨p.count+q.count,b,⟨?_,?_,?_⟩,max p.bagBound q.bagBound,?_⟩
  · rintro (v|v)
    · obtain ⟨i,h⟩ := p.cover.vertex v
      exact ⟨_,il i v h⟩
    · obtain ⟨i,h⟩ := q.cover.vertex v
      exact ⟨_,ir i v h⟩
  · intro x y h
    rcases Finset.mem_union.mp h with h | h
    · obtain ⟨⟨u,v⟩,he,eq⟩ := Finset.mem_map.mp h
      cases eq
      obtain ⟨i,hu,hv⟩ := p.cover.edge u v he
      exact ⟨_,il i u hu,il i v hv⟩
    · obtain ⟨⟨u,v⟩,he,eq⟩ := Finset.mem_map.mp h
      cases eq
      obtain ⟨i,hu,hv⟩ := q.cover.edge u v he
      exact ⟨_,ir i u hu,ir i v hv⟩
  · intro v i j k hij hjk hi hk
    cases v with
    | inl v =>
      obtain ⟨hi',hvi⟩ := (hl _ _).mp hi
      obtain ⟨hk',hvk⟩ := (hl _ _).mp hk
      have hj : j.val < p.count := lt_of_le_of_lt hjk hk'
      exact (hl _ _).mpr ⟨hj,p.cover.interval v ⟨i.val,hi'⟩ ⟨j.val,hj⟩ ⟨k.val,hk'⟩
        hij hjk hvi hvk⟩
    | inr v =>
      obtain ⟨hi',hvi⟩ := (hr _ _).mp hi
      obtain ⟨hk',hvk⟩ := (hr _ _).mp hk
      exact (hr _ _).mpr ⟨hi'.trans hij,q.cover.interval v _ _ _
        (Nat.sub_le_sub_right hij _) (Nat.sub_le_sub_right hjk _) hvi hvk⟩
  · intro i
    by_cases h : i.val < p.count
    · simpa only [b,dif_pos h,Finset.card_map] using (p.card_le ⟨i.val,h⟩).trans (le_max_left _ _)
    · have hi : i.val-p.count < q.count := by have := i.isLt; omega
      simpa only [b,dif_neg h,Finset.card_map] using
        (q.card_le ⟨i.val-p.count,hi⟩).trans (le_max_right _ _)

/-- Adds all new sites to each old bag. The allowed new clauses are
exactly those whose endpoints are anchored by the broadcast or old bags. -/
def BagLine.broadcast {V H : Type} [Fintype H] {E : Finset (V × V)}
    (p : BagLine E) (hp : 0 < p.count) (F : Finset ((V ⊕ H) × (V ⊕ H)))
    (h : ∀ u v, (Sum.inl u, Sum.inl v) ∈ F → (u,v) ∈ E) : BagLine F := by
  letI : Nonempty (Fin p.count) := ⟨⟨0,hp⟩⟩
  exact ⟨p.count,TwoCNFWidth.broadcastBags p.bags,TwoCNFWidth.broadcast_covers p.cover _ h,
    p.bagBound+Fintype.card H,fun i => by
      rw [TwoCNFWidth.broadcast_bag_card]; exact Nat.add_le_add_right (p.card_le i) _⟩

def isolatedLine (n : Nat) : BagLine (∅ : Finset (Fin n × Fin n)) where
  count := n
  bags i := {i}
  cover := ⟨fun v => ⟨v,by simp⟩,by simp,by
    intro v i j k hij hjk hi hk
    simp only [mem_singleton] at hi hk ⊢
    exact le_antisymm (hi ▸ hij) (hk ▸ hjk)⟩
  bagBound := 1
  card_le := by simp

def pathLine (n : Nat) : BagLine (CNFCompiler.pathEdges n) where
  count := n
  bags i := univ.filter (fun v : Fin n => v.val ≤ i.val ∧ i.val ≤ v.val+1)
  cover := by
    constructor
    · intro v
      exact ⟨v,by simp⟩
    · intro u v he
      have hs := (mem_filter.mp he).2
      change u.val+1 = v.val at hs
      exact ⟨v,by simp only [mem_filter,mem_univ,true_and]; omega,by simp⟩
    · intro v i j k hij hjk hi hk
      simp only [mem_filter,mem_univ,true_and] at hi hk ⊢
      exact ⟨hi.1.trans (show i.val ≤ j.val from hij),(show j.val ≤ k.val from hjk).trans hk.2⟩
  bagBound := 2
  card_le := by
    intro i
    let f : Fin n ↪ Nat := ⟨Fin.val,fun _ _ h => Fin.ext h⟩
    rw [← Finset.card_map f]
    calc
      _ ≤ ({i.val-1,i.val} : Finset Nat).card := by
        apply Finset.card_le_card
        intro x hx
        obtain ⟨v,hv,rfl⟩ := Finset.mem_map.mp hx
        have h := (Finset.mem_filter.mp hv).2
        simp only [Finset.mem_insert,Finset.mem_singleton]
        change v.val = i.val-1 ∨ v.val = i.val
        omega
      _ ≤ 2 := (Finset.card_insert_le _ _).trans (by simp)

end WidthPaper.FinalEmitter
