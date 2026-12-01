import DenseRankQuery
import Mathlib.Data.List.Sort

set_option autoImplicit false

namespace WidthPaper.ReductionComplete.Normalize

open ReadTwo

def sourceKeys {n : Nat} (cs : List (List (Literal n))) : List (Fin n) :=
  (cs.filter fun c => !CNFTrace.tautological c).flatMap (List.map Literal.index)

theorem tautological_normalize {n : Nat} (c : List (Literal n)) :
    CNFTrace.tautological (CNFTrace.normalizeClause c) = CNFTrace.tautological c := by
  apply Bool.eq_iff_iff.mpr
  simp only [CNFTrace.tautological,List.any_eq_true,List.contains_iff_mem,
    CNFTrace.mem_normalizeClause]

theorem sourceKeys_mem (s : SAT3) (v : Fin s.n) :
    v ∈ sourceKeys s.clauses ↔ v ∈ Emitter.usedIDs (CanonicalTrace.prune s) := by
  simp only [sourceKeys,Emitter.usedIDs,List.mem_flatMap,List.mem_map,List.mem_filter,
    List.mem_mergeSort,List.mem_dedup]
  constructor
  · rintro ⟨c,⟨hc,ht⟩,l,hl,rfl⟩
    have good : CNFTrace.tautological c = false := by cases eq : CNFTrace.tautological c <;> simp_all
    have hp : CNFTrace.normalizeClause c ∈ (CanonicalTrace.prune s).clauses := by
      change CNFTrace.normalizeClause c ∈ CNFTrace.normalized s
      exact (CNFTrace.mem_normalized s _).mpr ⟨⟨c,hc,rfl⟩,(tautological_normalize c).trans good⟩
    exact ⟨_,hp,l,(CNFTrace.mem_normalizeClause _ _).mpr hl,rfl⟩
  · rintro ⟨c,hc,l,hl,rfl⟩
    change c ∈ CNFTrace.normalized s at hc
    obtain ⟨⟨raw,hr,rfl⟩,hn⟩ := (CNFTrace.mem_normalized s _).mp hc
    refine ⟨raw,⟨hr,?_⟩,l,(CNFTrace.mem_normalizeClause _ _).mp hl,rfl⟩
    rw [← tautological_normalize raw,hn]
    rfl

#print axioms sourceKeys_mem

end WidthPaper.ReductionComplete.Normalize

