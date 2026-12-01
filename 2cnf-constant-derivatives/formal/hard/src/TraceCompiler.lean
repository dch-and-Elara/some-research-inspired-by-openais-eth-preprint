import ActualZero
import PhysicalOrder

namespace CNFTrace

open Crown CrownCompose CNFCompiler Finset

structure PositiveOutput where
  Vertex : Type
  finite : Fintype Vertex
  subst : DecidableEq Vertex
  clauses : Finset (Vertex × Vertex)
  threshold : Nat
  target : Bit

def PositiveOutput.yes (o : PositiveOutput) : Prop :=
  @BoundedDerivative o.Vertex o.subst (truth o.clauses) o.target o.threshold

def fixedOutput (zero yes : Bool) : PositiveOutput :=
  if zero then
    ⟨Fin 4,inferInstance,inferInstance,pathEdges 4,if yes then 4 else 1,0⟩
  else
    ⟨Fin 2,inferInstance,inferInstance,pathEdges 2,if yes then 2 else 1,1⟩

theorem fixedOutput_correct (zero yes : Bool) :
    (fixedOutput zero yes).yes ↔ yes = true := by
  cases zero <;> cases yes
  · simpa [fixedOutput,PositiveOutput.yes] using fixed_one 1
  · simpa [fixedOutput,PositiveOutput.yes] using fixed_one 2
  · simpa [fixedOutput,PositiveOutput.yes] using fixed_zero_no
  · simpa [fixedOutput,PositiveOutput.yes] using fixed_zero_yes

noncomputable def hardOutput (s : WidthPaper.SAT3) (zero : Bool) (h : live s) : PositiveOutput :=
  if zero then
    let c := ZeroChecked s h
    let order := physicalHelperOrder c publicRankZero
    ⟨EmittedZeroVertex s h,inferInstance,zeroVertexDecidableEq s h,emittedZeroEdges s h order,zeroBudget s h,0⟩
  else
    let c := OneChecked s h
    let order := physicalHelperOrder c publicRankOne
    let outer := emittedOneStage s h order
    ⟨_,inferInstance,inferInstance,outer.formula,outer.cost + ((firstOne c order).cost+s.n),1⟩

noncomputable def compile (s : WidthPaper.SAT3) (zero : Bool) : PositiveOutput := by
  classical
  exact if [] ∈ normalized s then fixedOutput zero false
    else if h : live s then hardOutput s zero h else fixedOutput zero true

theorem compile_correct (s : WidthPaper.SAT3) (zero : Bool) : (compile s zero).yes ↔ s.yes := by
  classical
  unfold compile
  split
  · rename_i hn
    rw [fixedOutput_correct]
    simp [empty_clause_no s hn]
  · rename_i he
    split
    · rename_i hl
      cases zero
      · exact emitted_one_iff s hl _
      · -- Use the decidable-equality instance of the actual zero graph.
        change @BoundedDerivative _ _ (truth (emittedZeroEdges s hl _)) 0 (zeroBudget s hl) ↔ s.yes
        exact emitted_zero_iff s hl _
    · rename_i hn
      have h1 : (normalized s).length ≤ 1 := by
        by_contra! hg
        exact hn ⟨he,hg⟩
      rw [fixedOutput_correct]
      simp [at_most_one_yes s he h1]

noncomputable def PositiveOutput.numbered {n : Nat} (o : PositiveOutput) (number : o.Vertex ≃ Fin n) :
    Finset (Fin n × Fin n) := relabelEdges number.toEmbedding o.clauses

theorem numbered_correct (s : WidthPaper.SAT3) (zero : Bool)
    (number : (compile s zero).Vertex ≃ Fin n) :
    BoundedDerivative (truth ((compile s zero).numbered number)) (compile s zero).target
      (compile s zero).threshold ↔ s.yes := by
  let o := compile s zero
  letI : DecidableEq o.Vertex := o.subst
  exact (bcd_relabel number o.clauses o.target o.threshold).trans (compile_correct s zero)

theorem compile_target (s : WidthPaper.SAT3) (zero : Bool) :
    (compile s zero).target = if zero then 0 else 1 := by
  unfold compile
  split
  · cases zero <;> rfl
  · split <;> cases zero <;> rfl

def PositiveOutput.distinct (o : PositiveOutput) : Prop := DistinctEdges o.clauses

theorem compile_distinct (s : WidthPaper.SAT3) (zero : Bool) :
    (compile s zero).distinct := by
  unfold compile
  split
  · cases zero <;> exact path_distinct _
  · split
    · rename_i h
      cases zero
      · exact edges_distinct _ (emittedOneStage s h _).distinct
      · let c := ZeroChecked s h
        letI : DecidableEq (Vert (FirstCount c) (ZeroBeta s)) :=
          WidthPaper.protectedVertexDecidableEq
        exact edges_distinct _ (sumEdges_distinct _ _
          (compressedBare_distinct _ (zeroBase_distinct c _ s.n)) (path_distinct _))
    · cases zero <;> exact path_distinct _

end CNFTrace
