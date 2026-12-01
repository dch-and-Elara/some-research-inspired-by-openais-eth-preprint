import NumericTriangleWidth
import TriangleNumbering

open CNFTrace CNFCompiler Finset

namespace WidthPaper.FinalEmitter

theorem numbered_triangle_live {I : Type} [Fintype I] [DecidableEq I] (c : Checked I)
    (rank : I → Nat) (m : Nat) (hr : Function.Injective rank) (hm : ∀ v, rank v < m)
    (hc : Fintype.card I = m) {B : Nat} (hB : NetLive c rank B)
    (F : Emitter.WireCNF (m+c.table.length))
    (h : F.map (fun lits => (lits.map Emitter.rawLiteral).toFinset) =
      (typedRowList c).map (numberedClause c rank m)) :
    ∀ j, (actualLive F j).card ≤ B := by
  classical
  let ws : (I ⊕ Fin c.table.length) ≃ Fin (Fintype.card (I ⊕ Fin c.table.length)) :=
    orderByKey (Sum.elim rank (fun i => Fintype.card I+i.val))
  let we := typedWireEquiv rank m c.table.length hr hm hc
  let rs := orderByKey (gateClauseRank c)
  have hlen : (typedRowList c).length = F.length := by
    simpa only [List.length_map] using (congrArg List.length h).symm
  let re := finiteRowNumber c hlen
  have ht : Fintype.card (GateClauseIndex c.gates)+Fintype.card (I ⊕ Fin c.table.length) =
      F.length+(m+c.table.length) := by
    have hx := Fintype.card_congr re
    simp only [Fintype.card_fin,Fintype.card_sum,hc] at hx ⊢
    rw [hx]
  intro j
  let u := Fin.cast ht.symm j
  rw [← card_map we.symm.toEmbedding]
  apply le_trans (card_le_card (t := gateLive (gateCNF c.gates c.out) rs ws u) ?_) (hB u)
  intro v hv
  obtain ⟨l,hl,rfl⟩ := mem_map.mp hv
  have hv' : (Emitter.wireSpan F (we (we.symm l))).Contains j := by
    simpa only [Equiv.apply_symm_apply] using (mem_filter.mp hl).2
  apply (numeric_interval_bridge (gateCNF c.gates c.out) rs ws F we re
    (fun v => (fallback_order_number rank m _ hr hm hc v).symm)
    (fun r => (compact_row_index c r).symm)
    (fun v s r => numeric_literal_at c rank m hr hm hc F h hlen r (v,s)) _ u).mp
  simpa only [u,Fin.cast_cast,Fin.cast_eq_self] using hv'

open private WidthPaper.Emitter.finiteGraph from FunctionalEmitter in
/-- The numeric emitter's actual nondegenerate triangle prefix. Its
clause conversion succeeds, all triangle edges are the canonical ones
under the given exact numbering, and all real prefix bags are narrow. -/
theorem actual_triangle_prefix {I : Type} [Fintype I] [DecidableEq I] (c : Checked I)
    (rank : I → Nat) (m : Nat) (hr : Function.Injective rank) (hm : ∀ v, rank v < m)
    (hc : Fintype.card I = m) {B : Nat} (hB : NetLive c rank B) :
    let net := Emitter.numberSchedule rank m (c.result,c.table)
    ∃ (F : Emitter.WireCNF (m+c.table.length)) (k : (typedRowList c).length = F.length),
      WidthPaper.Emitter.finiteGraph (m+c.table.length) (scheduledRawRows net) = some F ∧
      let e := numericSiteNumber c rank m hr hm hc k
      let x := Emitter.triangleInstance F 0
      x.ValidPath ∧
      (x.clauses.map (fun (u,v) => (u.index,v.index))).toFinset =
        CNFTrace.relabelEdges e.toEmbedding (positiveEdges (gateCNF c.gates c.out)) ∧
      ∀ bag ∈ x.bags, bag.length ≤ 3*B+3 := by
  obtain ⟨F,hF,h⟩ := actual_finite_gateCNF c rank m hr hm
  have hlen : (typedRowList c).length = F.length := by
    simpa only [List.length_map] using (congrArg List.length h).symm
  refine ⟨F,hlen,hF,Emitter.triangle_valid _ _,?_ ,?_⟩
  · exact numeric_triangle_edges c rank m hr hm hc F h hlen
  · exact numeric_triangle_bag_limit F _ B (numbered_triangle_live c rank m hr hm hc hB F h)

open private WidthPaper.Emitter.finiteGraph from FunctionalEmitter in
theorem actual_word_one_triangle (s : SAT3) (h : live (CanonicalTrace.source s)) :
    let p := CanonicalTrace.source s
    let c := OneChecked p h
    let m := 2*p.n+addressWidth p
    let net := Emitter.numberSchedule publicRankOne m (c.result,c.table)
    Emitter.positiveInput (CanonicalTrace.prune s) false = .nontrivial p.n net ∧
      ∃ F : Emitter.WireCNF (m+c.table.length),
        WidthPaper.Emitter.finiteGraph (m+c.table.length) (scheduledRawRows net) = some F ∧
        (Emitter.triangleInstance F 0).ValidPath ∧
        ∀ bag ∈ (Emitter.triangleInstance F 0).bags, bag.length ≤ 3*(addressWidth p+10)+3 := by
  dsimp only
  let p := CanonicalTrace.source s
  refine ⟨(CanonicalTrace.actual_positive_inputs s h).1,?_⟩
  obtain ⟨F,_,hF,hv,_,hb⟩ := actual_triangle_prefix (OneChecked p h) publicRankOne
    (2*p.n+addressWidth p) publicRankOne_injective publicRankOne_bound (publicCardOne ..)
    (one_checked_live p h)
  exact ⟨F,hF,hv,hb⟩

open private WidthPaper.Emitter.finiteGraph from FunctionalEmitter in
theorem actual_word_zero_triangle (s : SAT3) (h : live (CanonicalTrace.source s)) :
    let p := CanonicalTrace.source s
    let c := ZeroChecked p h
    let m := 2*p.n+addressWidth p+1
    let net := Emitter.numberSchedule publicRankZero m (c.result,c.table)
    Emitter.positiveInput (CanonicalTrace.prune s) true = .nontrivial p.n net ∧
      ∃ F : Emitter.WireCNF (m+c.table.length),
        WidthPaper.Emitter.finiteGraph (m+c.table.length) (scheduledRawRows net) = some F ∧
        (Emitter.triangleInstance F 0).ValidPath ∧
        ∀ bag ∈ (Emitter.triangleInstance F 0).bags, bag.length ≤ 3*(addressWidth p+11)+3 := by
  dsimp only
  let p := CanonicalTrace.source s
  refine ⟨(CanonicalTrace.actual_positive_inputs s h).2,?_⟩
  obtain ⟨F,_,hF,hv,_,hb⟩ := actual_triangle_prefix (ZeroChecked p h) publicRankZero
    (2*p.n+addressWidth p+1) publicRankZero_injective publicRankZero_bound (publicCardZero ..)
    (zero_checked_live p h)
  exact ⟨F,hF,hv,hb⟩

#print axioms actual_word_one_triangle
#print axioms actual_word_zero_triangle
#print axioms numbered_triangle_live
#print axioms actual_triangle_prefix

end WidthPaper.FinalEmitter
