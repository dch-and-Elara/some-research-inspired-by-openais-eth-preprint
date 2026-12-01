import BagLine
import FunctionalEmitter

open Finset
namespace WidthPaper.FinalEmitter

/-- Orient and enumerate the actual finite edge set by numeric endpoint.
This executable finite enumeration is independent of classical enumeration
of unnamed vertices. Its input is already indexed by the output IDs. -/
def wireEdges {n : Nat} (E : Finset (Fin n × Fin n)) :
    List (Literal n × Literal n) :=
  (CNFTrace.orderedClauseList E).map fun (a,b) => (⟨a,true⟩,⟨b,true⟩)

def encodedLine {n : Nat} {E : Finset (Fin n × Fin n)} (p : BagLine E) (K : Nat) :
    PathInstance :=
  ⟨n,wireEdges E,K,List.ofFn (fun i => (p.bags i).sort (· ≤ ·))⟩

theorem encodedLine_edges {n : Nat} {E : Finset (Fin n × Fin n)} (p : BagLine E) (K : Nat) :
    ((encodedLine p K).clauses.map fun c => (c.1.index,c.2.index)).toFinset =
      E.image CNFTrace.orient := by
  simp only [encodedLine,wireEdges,List.map_map,Function.comp_def]
  have hm : (fun x : Fin n × Fin n => (x.1,x.2)) = id := by
    funext x
    cases x
    rfl
  rw [hm,List.map_id,CNFTrace.orderedClauseList_graph]

theorem encodedLine_bound {n : Nat} {E : Finset (Fin n × Fin n)} (p : BagLine E) (K : Nat) :
    ∀ b ∈ (encodedLine p K).bags, b.length ≤ p.bagBound := by
  intro b hb
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hb
  rw [Finset.length_sort]
  exact p.card_le _

private theorem fold_max_le {α : Type*} (f : α → Nat) (xs : List α) (a b : Nat)
    (ha : a ≤ b) (h : ∀ x ∈ xs, f x ≤ b) :
    xs.foldl (fun k x => max k (f x)) a ≤ b := by
  induction xs generalizing a with
  | nil => exact ha
  | cons x xs ih =>
    exact ih _ (max_le ha (h x (List.mem_cons_self ..)))
      (fun y hy => h y (List.mem_cons_of_mem _ hy))

theorem width_of_bag_bound (x : PathInstance) (b : Nat)
    (h : ∀ a ∈ x.bags, a.length ≤ b) :
    x.width ≤ b - 1 :=
  Nat.sub_le_sub_right (fold_max_le List.length x.bags 0 b (Nat.zero_le _) h) 1

theorem encodedLine_width {n : Nat} {E : Finset (Fin n × Fin n)} (p : BagLine E) (K : Nat) :
    (encodedLine p K).width ≤ p.bagBound - 1 :=
  width_of_bag_bound _ _ (encodedLine_bound _ _)

theorem encodedLine_nodup {n : Nat} {E : Finset (Fin n × Fin n)} (p : BagLine E) (K : Nat)
    (i : Fin (encodedLine p K).bags.length) : ((encodedLine p K).bags.get i).Nodup := by
  rw [List.get_eq_getElem]
  simp [encodedLine,Finset.sort_nodup]

end WidthPaper.FinalEmitter
