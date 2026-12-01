import TraceCompiler

namespace CNFTrace

open Finset Crown

def orient {n : Nat} (p : Fin n × Fin n) : Fin n × Fin n :=
  if p.1 ≤ p.2 then p else p.swap

def orderedClauseList {n : Nat} (E : Finset (Fin n × Fin n)) : List (Fin n × Fin n) :=
  ((List.finRange n).flatMap fun a => (List.finRange n).map fun b => (a,b)).filter
    fun p => decide (p ∈ E.image orient)

theorem orderedClauseList_graph {n : Nat} (E : Finset (Fin n × Fin n)) :
    (orderedClauseList E).toFinset = E.image orient := by
  ext ⟨a,b⟩
  simp [orderedClauseList,List.mem_flatMap]

private theorem orient_or (U : Finset (Fin n)) (p : Fin n × Fin n) :
    ((orient p).1 ∈ U ∨ (orient p).2 ∈ U) ↔ p.1 ∈ U ∨ p.2 ∈ U := by
  unfold orient
  split <;> simp [or_comm]

theorem orderedClauseList_truth {n : Nat} (E : Finset (Fin n × Fin n)) :
    truth (orderedClauseList E).toFinset = truth E := by
  classical
  rw [orderedClauseList_graph]
  funext U
  have hs : Satisfies (E.image orient) U ↔ Satisfies E U := by
    constructor
    · intro h p hp
      exact (orient_or U p).mp (h _ (mem_image_of_mem _ hp))
    · intro h p hp
      obtain ⟨q,hq,rfl⟩ := mem_image.mp hp
      exact (orient_or U q).mpr (h _ hq)
  exact congrArg (fun P => @bit P (Classical.propDecidable _)) (propext hs)

noncomputable def emittedClauses (s : WidthPaper.SAT3) (zero : Bool)
    (number : (compile s zero).Vertex ≃ Fin n) : List (Fin n × Fin n) :=
  orderedClauseList ((compile s zero).numbered number)

theorem emittedClauses_correct (s : WidthPaper.SAT3) (zero : Bool)
    (number : (compile s zero).Vertex ≃ Fin n) :
    BoundedDerivative (truth (emittedClauses s zero number).toFinset)
      (compile s zero).target (compile s zero).threshold ↔ s.yes := by
  rw [emittedClauses,orderedClauseList_truth]
  exact numbered_correct s zero number

end CNFTrace
