import ReadTwoDP
import Mathlib.Data.Finset.Card

namespace WidthPaper

def clausePartners {n : Nat} (i : Fin n) (c : Literal n × Literal n) : List (Fin n) :=
  (if c.1.index = i then [c.2.index] else []) ++
  (if c.2.index = i then [c.1.index] else [])

theorem clausePartners_length {n : Nat} (i : Fin n) (c : Literal n × Literal n) :
    (clausePartners i c).length = [c.1.index,c.2.index].count i := by
  by_cases hl : c.1.index = i <;> by_cases hr : c.2.index = i <;>
    simp [clausePartners,hl,hr]

theorem partners_length {n : Nat} (i : Fin n) (cs : List (Literal n × Literal n)) :
    (cs.flatMap (clausePartners i)).length =
      (cs.flatMap (fun (l,r) => [l.index,r.index])).count i := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    simp only [List.flatMap_cons,List.length_append,List.count_append,clausePartners_length,ih]

def PathInstance.primalNeighbors (x : PathInstance) (i : Fin x.n) : Finset (Fin x.n) :=
  (x.clauses.flatMap (clausePartners i)).toFinset.erase i

theorem PathInstance.read_two_degree (x : PathInstance) (h : x.ReadAtMost 2) (i : Fin x.n) :
    (x.primalNeighbors i).card ≤ 2 := by
  have hs : (x.primalNeighbors i).card ≤ (x.clauses.flatMap (clausePartners i)).toFinset.card :=
    Finset.card_erase_le
  exact hs.trans ((List.toFinset_card_le (l := x.clauses.flatMap (clausePartners i))).trans ((partners_length i x.clauses).le.trans (h i)))

theorem PathInstance.mem_primalNeighbors (x : PathInstance) (i j : Fin x.n) :
    j ∈ x.primalNeighbors i ↔ j ≠ i ∧ ∃ c ∈ x.clauses,
      (c.1.index = i ∧ c.2.index = j) ∨ (c.2.index = i ∧ c.1.index = j) := by
  simp only [PathInstance.primalNeighbors, Finset.mem_erase, List.mem_toFinset, List.mem_flatMap]
  apply and_congr_right
  intro _
  apply exists_congr
  intro c
  apply and_congr_right
  intro _
  by_cases hl : c.1.index = i <;> by_cases hr : c.2.index = i <;>
    simp [clausePartners,hl,hr,eq_comm]

namespace ReadTwo

noncomputable def responseFamily {Outside : Type} [Fintype Outside]
    (t : Outside → Table) : Family := by
  classical
  exact Finset.univ.image t

/-- Leaving a slot outside enumerates both new exterior values of that slot. -/
theorem forget_external_family {Outside : Type} [Fintype Outside]
    (t : Outside → Table) (slot : Fin 3) :
    ((responseFamily t).image (fun row => slice row slot false) ∪
       (responseFamily t).image (fun row => slice row slot true)) =
      responseFamily (fun (p : Outside × Bool) => slice (t p.1) slot p.2) := by
  classical
  ext q
  simp only [Finset.mem_union, Finset.mem_image, responseFamily, Finset.mem_univ, true_and]
  constructor
  · rintro (⟨table,⟨o,he⟩,hq⟩ | ⟨table,⟨o,he⟩,hq⟩)
    · exact ⟨(o,false),he ▸ hq⟩
    · exact ⟨(o,true),he ▸ hq⟩
  · rintro ⟨⟨o,b⟩,hq⟩
    cases b
    · exact Or.inl ⟨t o,⟨o,rfl⟩,hq⟩
    · exact Or.inr ⟨t o,⟨o,rfl⟩,hq⟩

/-- Summing a slot pairs the two values for the same exterior assignment. -/
theorem forget_selected_family {Outside : Type} [Fintype Outside]
    (t : Outside → Table) (slot : Fin 3) :
    (responseFamily t).image (fun row => sumOut row slot) =
      responseFamily (fun o => sumOut (t o) slot) := by
  classical
  unfold responseFamily
  rw [Finset.image_image]
  rfl

end ReadTwo

end WidthPaper
