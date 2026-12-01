import ScheduleFieldSerialize

set_option autoImplicit false

namespace WidthPaper.ReductionComplete.Normalize

open ReadTwo Emitter

private def literalScalars {n : Nat} (l : Literal n) : List Scalar := [.inl l.sign,.inr l.index.val]

def pathScalars (x : PathInstance) : List Scalar :=
  [.inr x.n,.inr x.budget,.inr x.clauses.length] ++
    x.clauses.flatMap (fun (a,b) => literalScalars a ++ literalScalars b) ++
    [.inr x.bags.length] ++ x.bags.flatMap (fun bag => .inr bag.length::bag.map (fun v => .inr v.val))

theorem pathScalars_exact (x : PathInstance) : (pathScalars x).map scalarField = pathFields x := by
  have cl : (fun a : Literal x.n × Literal x.n =>
      [Field.bit a.1.sign,natField a.1.index.val,Field.bit a.2.sign,natField a.2.index.val]) = clauseFields := by
    funext a
    rfl
  have bg : (fun a : List (Fin x.n) => natField a.length :: a.map (fun v => natField v.val)) = bagFields := by
    funext b
    unfold bagFields fieldList
    rw [List.map_eq_flatMap]
  simp [pathScalars,pathFields,fieldList,literalScalars,
    List.map_flatMap,scalarField,Function.comp_def,List.append_assoc,cl,bg]

private theorem bagLength_le_total {n : Nat} {bs : List (List (Fin n))} {b : List (Fin n)}
    (h : b ∈ bs) : b.length ≤ (bs.map List.length).sum := by
  induction bs with
  | nil => simp at h
  | cons a bs ih =>
    simp only [List.map_cons,List.sum_cons]
    rcases List.mem_cons.mp h with rfl | mem
    · exact Nat.le_add_right _ _
    · exact (ih mem).trans (Nat.le_add_left _ _)

theorem pathScalars_bounded (x : PathInstance) :
    ∀ n, Sum.inr n ∈ pathScalars x →
      n ≤ x.n+x.budget+x.clauses.length+x.bags.length+(x.bags.map List.length).sum := by
  intro n h
  unfold pathScalars at h
  simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with ((((a | b | c) | e) | d) | f)
  · have eq := Sum.inr.inj a
    omega
  · have eq := Sum.inr.inj b
    omega
  · have eq := Sum.inr.inj c
    omega
  · obtain ⟨⟨a,b⟩,_,he⟩ := List.mem_flatMap.mp e
    simp only [literalScalars,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false,
      reduceCtorEq,false_or] at he
    rcases he with eq | eq
    · have q := a.index.isLt
      have h := Sum.inr.inj eq
      omega
    · have q := b.index.isLt
      have h := Sum.inr.inj eq
      omega
  · have eq := Sum.inr.inj d
    omega
  · obtain ⟨bag,hb,hf⟩ := List.mem_flatMap.mp f
    rcases List.mem_cons.mp hf with e | e
    · have q := bagLength_le_total hb
      have same := Sum.inr.inj e
      omega
    · obtain ⟨v,_,hv⟩ := List.mem_map.mp e
      have same := Sum.inr.inj hv
      have small := v.isLt
      omega

/-- From the corresponding unary intermediate fields, the ordinary
serializer produces the exact public path instance word. -/
theorem pathScalarSerialize_runs (x : PathInstance) :
    let M := x.n+x.budget+x.clauses.length+x.bags.length+(x.bags.map List.length).sum
    ∃ t ≤ 10*scalarBudget M (pathScalars x).length+5,
      scalarSerializeMachine.Runs (scalarSerializeMachine.initial (scalarStream (pathScalars x))) t x.word := by
  dsimp only
  obtain ⟨t,ht,run⟩ := scalarSerializeMachine_runs (pathScalars x) _ (pathScalars_bounded x)
  rw [pathScalars_exact,pathFields_encode] at run
  exact ⟨t,ht,run⟩

#print axioms pathScalars_exact
#print axioms pathScalarSerialize_runs

end WidthPaper.ReductionComplete.Normalize

