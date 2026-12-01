import NumericSites

open CNFTrace CNFCompiler Finset

namespace WidthPaper.FinalEmitter

open private WidthPaper.Emitter.wireBlock WidthPaper.Emitter.clauseBlock WidthPaper.Emitter.site
  WidthPaper.Emitter.pair WidthPaper.Emitter.triangle WidthPaper.Emitter.cross from TriangleLayout in
theorem numeric_triangle_edges {I : Type} [Fintype I] [DecidableEq I] (c : Checked I)
    (rank : I → Nat) (m : Nat) (hr : Function.Injective rank) (hm : ∀ x, rank x < m)
    (hc : Fintype.card I = m) (F : Emitter.WireCNF (m+c.table.length))
    (h : F.map (fun lits => (lits.map Emitter.rawLiteral).toFinset) =
      (typedRowList c).map (numberedClause c rank m))
    (hk : (typedRowList c).length = F.length) :
    let e := numericSiteNumber c rank m hr hm hc hk
    (Emitter.triangleClauses F |>.map (fun (u,v) => (u.index,v.index)) |>.toFinset) =
      CNFTrace.relabelEdges e.toEmbedding (positiveEdges (gateCNF c.gates c.out)) := by
  classical
  dsimp only
  let e := numericSiteNumber c rank m hr hm hc hk
  let wire := typedWireEquiv rank m c.table.length hr hm hc
  let row := finiteRowNumber c hk
  let block := ((Equiv.sumCongr wire row).trans finSumFinEquiv)
  have hsite (g : Wire (I ⊕ Fin c.table.length) (GateClauseIndex c.gates)) (p : Fin 3) :
      e (g,p) = WidthPaper.Emitter.site (block g) p := by
    apply Fin.ext
    change p.val+3*(block g).val = 3*(block g).val+p.val
    omega
  have hwire (w : I ⊕ Fin c.table.length) : block (.inl w) =
      WidthPaper.Emitter.wireBlock (c := F.length) (wire w) := rfl
  have hrow (r : GateClauseIndex c.gates) : block (.inr r) =
      WidthPaper.Emitter.clauseBlock (w := m+c.table.length) (row r) := by
    apply Fin.ext
    rfl
  have tri (g p q) : (WidthPaper.Emitter.pair (WidthPaper.Emitter.site (block g) p)
      (WidthPaper.Emitter.site (block g) q) :
        WidthPaper.Literal _ × WidthPaper.Literal _).1.index = e (g,p) := (hsite _ _).symm
  have cross (r : GateClauseIndex c.gates) (l : (I ⊕ Fin c.table.length) × Bool) :
      (e (clauseEdge r l).1,e (clauseEdge r l).2) =
        (WidthPaper.Emitter.site (WidthPaper.Emitter.wireBlock (c := F.length) (wire l.1))
          (if l.2 then 1 else 0), WidthPaper.Emitter.site
          (WidthPaper.Emitter.clauseBlock (w := m+c.table.length) (row r)) 0) := by
    rcases l with ⟨l,hl⟩
    cases hl <;> simp [clauseEdge,terminal,hsite,hwire,hrow]
  ext edge
  simp only [List.mem_toFinset,List.mem_map,Emitter.triangleClauses,List.mem_append,List.mem_flatMap,
    List.mem_finRange,true_and,CNFTrace.relabelEdges,mem_map,mem_positiveEdges]
  constructor
  · rintro ⟨⟨a,b⟩,(⟨g,hg⟩ | ⟨i,hi⟩),rfl⟩
    · let w := block.symm g
      have hw : block w = g := block.apply_symm_apply g
      rw [← hw] at hg
      simp only [WidthPaper.Emitter.triangle,List.mem_cons,List.not_mem_nil,or_false] at hg
      rcases hg with hg | hg | hg
      · cases hg
        exact ⟨((w,0),(w,1)),Or.inl ⟨w,by simp [triEdges]⟩,
          Prod.ext (tri w 0 1).symm (hsite w 1)⟩
      · cases hg
        exact ⟨((w,0),(w,2)),Or.inl ⟨w,by simp [triEdges]⟩,
          Prod.ext (tri w 0 2).symm (hsite w 2)⟩
      · cases hg
        exact ⟨((w,1),(w,2)),Or.inl ⟨w,by simp [triEdges]⟩,
          Prod.ext (tri w 1 2).symm (hsite w 2)⟩
    · let r := row.symm i
      have hri : row r = i := row.apply_symm_apply i
      rw [← hri] at hi
      obtain ⟨l,hL,hl⟩ := List.mem_map.mp hi
      let u := wire.symm l.index
      have hw : wire u = l.index := wire.apply_symm_apply _
      have lt : (⟨wire u,l.sign⟩ : WidthPaper.Literal _) = l := by
        rcases l with ⟨v,b⟩
        exact congrArg (fun x => (⟨x,b⟩ : WidthPaper.Literal _)) hw
      have hu : (u,l.sign) ∈ gateCNF c.gates c.out r :=
        (numeric_literal_at c rank m hr hm hc F h hk r (u,l.sign)).mp (lt ▸ hL)
      refine ⟨clauseEdge r (u,l.sign),Or.inr ⟨r,(u,l.sign),hu,rfl⟩,?_⟩
      change (e (clauseEdge r (u,l.sign)).1,e (clauseEdge r (u,l.sign)).2) = _
      rw [cross,hw,← hl]
      rfl
  · rintro ⟨edge,(⟨g,hg⟩ | ⟨r,l,hl,rfl⟩),rfl⟩
    · simp only [triEdges,mem_insert,mem_singleton] at hg
      rcases hg with rfl | rfl | rfl
      · refine ⟨WidthPaper.Emitter.pair (WidthPaper.Emitter.site (block g) 0)
          (WidthPaper.Emitter.site (block g) 1),Or.inl ⟨block g,?_⟩,?_⟩
        · simp [WidthPaper.Emitter.triangle]
        · exact Prod.ext (tri g 0 1) (hsite g 1).symm
      · refine ⟨WidthPaper.Emitter.pair (WidthPaper.Emitter.site (block g) 0)
          (WidthPaper.Emitter.site (block g) 2),Or.inl ⟨block g,?_⟩,?_⟩
        · simp [WidthPaper.Emitter.triangle]
        · exact Prod.ext (tri g 0 2) (hsite g 2).symm
      · refine ⟨WidthPaper.Emitter.pair (WidthPaper.Emitter.site (block g) 1)
          (WidthPaper.Emitter.site (block g) 2),Or.inl ⟨block g,?_⟩,?_⟩
        · simp [WidthPaper.Emitter.triangle]
        · exact Prod.ext (tri g 1 2) (hsite g 2).symm
    · let a : WidthPaper.Literal (m+c.table.length) := ⟨wire l.1,l.2⟩
      have ha := (numeric_literal_at c rank m hr hm hc F h hk r l).mpr hl
      refine ⟨WidthPaper.Emitter.pair
        (WidthPaper.Emitter.site (WidthPaper.Emitter.wireBlock (c := F.length) (wire l.1))
          (if l.2 then 1 else 0))
        (WidthPaper.Emitter.site (WidthPaper.Emitter.clauseBlock (w := m+c.table.length) (row r)) 0),
        Or.inr ⟨row r,?_⟩,?_⟩
      · exact List.mem_map.mpr ⟨a,ha,rfl⟩
      · exact (cross r l).symm

#print axioms numeric_triangle_edges

end WidthPaper.FinalEmitter
