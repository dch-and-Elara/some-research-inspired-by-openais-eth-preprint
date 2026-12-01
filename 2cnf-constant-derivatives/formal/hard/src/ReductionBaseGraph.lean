import ReductionGadgetEdges

set_option autoImplicit false

namespace WidthPaper.ReductionComplete

open Finset CNFTrace CNFCompiler CrownCompose Emitter FinalTail FinalEmitter

def payloadEdges (z : Bool) (n : Nat) :
    Finset (Fin (payloadSize z n) × Fin (payloadSize z n)) :=
  if z then pathEdges _ else ∅

theorem payload_presents (a : Nat) (z : Bool) (n : Nat) :
    Presents (fun i : Fin (payloadSize z n) => a+i.val) (payloadEdges z n)
      ((pathPairs a (payloadSize z n)).map fun (u,v) => positiveEdge u v) := by
  cases z
  · simpa [payloadEdges,payloadSize,pathPairs,ids] using
      presents_empty (fun i : Fin 1 => a+i.val)
  · exact presents_path a (3*n+1)

open private WidthPaper.Emitter.triangle WidthPaper.Emitter.cross WidthPaper.Emitter.pair
  WidthPaper.Emitter.site WidthPaper.Emitter.wireBlock WidthPaper.Emitter.clauseBlock from TriangleLayout in
theorem triangle_ordered {w : Nat} (F : WireCNF w) (e : Literal (3*(w+F.length)) × Literal (3*(w+F.length)))
    (he : e ∈ (triangleInstance F 0).clauses) : e.1.index.val ≤ e.2.index.val := by
  change e ∈ triangleClauses F at he
  rw [triangleClauses,List.mem_append] at he
  rcases he with h | h
  · obtain ⟨g,_,hm⟩ := List.mem_flatMap.mp h
    simp only [WidthPaper.Emitter.triangle,List.mem_cons,List.not_mem_nil,or_false] at hm
    rcases hm with rfl | rfl | rfl <;>
      simp [WidthPaper.Emitter.pair,WidthPaper.Emitter.site]
  · obtain ⟨j,_,hm⟩ := List.mem_flatMap.mp h
    obtain ⟨l,_,rfl⟩ := List.mem_map.mp hm
    have hl := l.index.isLt
    change 3*l.index.val+(if l.sign then (1 : Fin 3) else 0).val ≤ 3*(w+j.val)+0
    cases l.sign <;> simp <;> omega

theorem triangle_presents {I : Type} [Fintype I] [DecidableEq I] (c : Checked I)
    (rank : I → Nat) (m : Nat) (hr : Function.Injective rank) (hm : ∀ i, rank i < m)
    (hc : Fintype.card I = m) (f : WireCNF (m+c.table.length))
    (hf : f.map (fun lits => (lits.map rawLiteral).toFinset) =
      (typedRowList c).map (numberedClause c rank m))
    (hl : (typedRowList c).length = f.length) :
    Presents (fun i => (numericSiteNumber c rank m hr hm hc hl i).val)
      (positiveEdges (gateCNF c.gates c.out)) ((rawLayoutOf (triangleInstance f 0)).edges.toList) := by
  let x := triangleInstance f 0
  let e := numericSiteNumber c rank m hr hm hc hl
  have hGraph := numeric_triangle_edges c rank m hr hm hc f hf hl
  have recover (l : Literal x.n × Literal x.n) (h : l ∈ x.clauses) :
      rawPair l = positiveEdge l.1.index.val l.2.index.val := by
    have hp := (triangle_shape f 0).1 l h
    have hs := triangle_ordered f l h
    exact Prod.ext (Prod.ext (Nat.min_eq_left hs).symm hp.1)
      (Prod.ext (Nat.max_eq_right hs).symm hp.2)
  intro u
  change u ∈ x.clauses.map rawPair ↔ _
  constructor
  · rintro hu
    obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hu
    have ht : (l.1.index,l.2.index) ∈ (x.clauses.map (fun (u,v) => (u.index,v.index))).toFinset :=
      List.mem_toFinset.mpr (List.mem_map.mpr ⟨l,hl,rfl⟩)
    change _ ∈ ((triangleClauses f).map (fun (u,v) => (u.index,v.index))).toFinset at ht
    rw [hGraph] at ht
    obtain ⟨⟨a,b⟩,hm,he⟩ := mem_map.mp ht
    have ea : e a = l.1.index := congrArg Prod.fst he
    have eb : e b = l.2.index := congrArg Prod.snd he
    exact ⟨(a,b),hm,by rw [imageEdge,ea,eb,← recover l hl]⟩
  · rintro ⟨⟨a,b⟩,hm,rfl⟩
    have ht : (e a,e b) ∈ (x.clauses.map (fun (u,v) => (u.index,v.index))).toFinset := by
      change _ ∈ ((triangleClauses f).map (fun (u,v) => (u.index,v.index))).toFinset
      rw [hGraph]
      exact mem_map.mpr ⟨(a,b),hm,rfl⟩
    obtain ⟨l,hl,he⟩ := List.mem_map.mp (List.mem_toFinset.mp ht)
    have ea : l.1.index = e a := congrArg Prod.fst he
    have eb : l.2.index = e b := congrArg Prod.snd he
    exact List.mem_map.mpr ⟨l,hl,by rw [recover l hl,imageEdge,ea,eb]⟩

#print axioms payload_presents
#print axioms triangle_presents

end WidthPaper.ReductionComplete


