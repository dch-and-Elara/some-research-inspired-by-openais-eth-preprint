import RawReadTwo

namespace WidthPaper.Raw2CNF

private def asBinary {n : Nat} (c : List (Literal n)) : List (Literal n × Literal n) :=
  match c with
  | [l,r] => [(l,r)]
  | _ => []

/-- The primal graph only needs the two-literal clauses. Unary constraints
have no neighbour and their literal still counts toward the raw promise. -/
def binaryGraph (x : Raw2CNF) : PathInstance :=
  ⟨x.n,x.clauses.flatMap asBinary,x.budget,[]⟩

private theorem asBinary_incidence {n : Nat} (i : Fin n) (c : List (Literal n)) :
    ((asBinary c).flatMap (fun (l,r) => [l.index,r.index])).count i ≤
      (c.map Literal.index).count i := by
  cases c with
  | nil => rfl
  | cons l rest =>
    cases rest with
    | nil => simp [asBinary]
    | cons r rest => cases rest <;> simp [asBinary]

theorem binaryGraph_read_two {x : Raw2CNF} (h : x.ReadTwo) :
    x.binaryGraph.ReadAtMost 2 := by
  intro i
  have hl (cs : List (List (Literal x.n))) :
      ((cs.flatMap asBinary).flatMap (fun (l,r) => [l.index,r.index])).count i ≤
        (cs.flatMap (List.map Literal.index)).count i := by
    induction cs with
    | nil => rfl
    | cons c cs ih =>
      simp only [List.flatMap_cons,List.flatMap_append,List.count_append]
      exact Nat.add_le_add (asBinary_incidence i c) ih
  exact (hl _).trans (h i)

theorem primal_degree_two {x : Raw2CNF} (h : x.ReadTwo) (i : Fin x.n) :
    (x.binaryGraph.primalNeighbors i).card ≤ 2 :=
  PathInstance.read_two_degree _ (binaryGraph_read_two h) i

def used (x : Raw2CNF) : Finset (Fin x.n) :=
  (x.clauses.flatMap (List.map Literal.index)).toFinset

theorem unused_iff_not_used (x : Raw2CNF) (i : Fin x.n) :
    x.Unused i ↔ i ∉ x.used := by
  simp [Unused,used,List.mem_flatMap,eq_comm]

theorem has_unused_iff (x : Raw2CNF) : (∃ i, x.Unused i) ↔ x.used.card < x.n := by
  have hcard : x.used.card < x.n ↔ x.used ≠ Finset.univ := by
    simpa only [Fintype.card_fin] using Finset.card_lt_iff_ne_univ x.used
  rw [hcard]
  constructor
  · rintro ⟨i,hi⟩ he
    exact (unused_iff_not_used x i).mp hi (he ▸ Finset.mem_univ i)
  · intro h
    obtain ⟨i,hi⟩ : ∃ i, i ∉ x.used := by
      by_contra! hc
      exact h (Finset.eq_univ_of_forall hc)
    exact ⟨i,(unused_iff_not_used x i).mpr hi⟩

end WidthPaper.Raw2CNF

#print axioms WidthPaper.Raw2CNF.primal_degree_two
#print axioms WidthPaper.Raw2CNF.has_unused_iff

