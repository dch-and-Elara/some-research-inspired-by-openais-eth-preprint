import CrownLayout

open Finset CNFTrace CNFCompiler CrownCompose

namespace WidthPaper.FinalEmitter

noncomputable def oneLine (p : SAT3) (h : live p) :
    BagLine (hardOutput p false h).clauses := by
  let c := OneChecked p h
  let order := physicalHelperOrder c publicRankOne
  let e := Equiv.sumAssoc (Fin (FirstCount c)) (AddrVars (Fin p.n) (Fin (addressWidth p))) (Fin 1)
  let P := ((normalLine c publicRankOne order).join (isolatedLine 1)).rename e
  have hd : CNFTrace.relabelEdges e.toEmbedding
      (sumEdges (normalGraph c order) (∅ : Finset (Fin 1 × Fin 1))) = oneBase c order := by
    simp only [sumEdges,map_empty,union_empty,oneBase,CNFTrace.relabelEdges,Finset.map_map]
    congr 1
  let Q : BagLine (oneBase c order) := hd ▸ P
  have hEq := one_crown_is_compressedFor (oneBase c order) (oneBase_distinct c order)
  change BagLine (outerStage (oneBase c order) (oneBase_distinct c order)).formula
  rw [hEq]
  exact fullLine Q (isolatedLine 1) (by decide)

noncomputable def zeroLine (p : SAT3) (h : live p) :
    BagLine (hardOutput p true h).clauses := by
  classical
  let c := ZeroChecked p h
  let order := physicalHelperOrder c publicRankZero
  let q := zeroFirstBudget p h
  let Q : BagLine (zeroBase c order p.n) :=
    ((normalLine c publicRankZero order).join (pathLine (3*p.n+1))).rename (firstReindex c p.n)
  change BagLine (protectedOuterEdges (zeroBase c order p.n) q)
  rw [zero_crown_is_compressedFor]
  exact fullLine Q (pathLine (3*q+1)) (by change 0 < 3*q+1; omega)

noncomputable def actualLine (p : SAT3) (zero : Bool) : BagLine (compile p zero).clauses := by
  classical
  by_cases he : [] ∈ normalized p
  · rw [compile,if_pos he]
    cases zero
    · exact pathLine 2
    · exact pathLine 4
  · by_cases h : live p
    · rw [compile,if_neg he,dif_pos h]
      cases zero
      · exact oneLine p h
      · exact zeroLine p h
    · rw [compile,if_neg he,dif_neg h]
      cases zero
      · exact pathLine 2
      · exact pathLine 4

def bagWords {V : Type} {E : Finset (V × V)} (line : BagLine E) (number : V ≃ Fin n) :
    List (List (Fin n)) :=
  List.ofFn (fun i => ((line.bags i).map number.toEmbedding).sort (· ≤ ·))

/-- The canonical positive edge list and its own transported path bags. -/
noncomputable def positiveInstance (s : SAT3) (zero : Bool) : PathInstance :=
  let p := CanonicalTrace.source s
  tracePositive p zero (bagWords (actualLine p zero) (numberOutput p zero))

theorem trace_positive_clauses (p : SAT3) (zero : Bool)
    (bags : List (List (EmittedVertices p zero))) :
    (tracePositive p zero bags).clauses =
      (emitList p zero).map fun (u,v) => (⟨u,true⟩,⟨v,true⟩) := by
  simp [tracePositive,formulaInstance,clausePorts,CopyParity.CNF.originalClauses,
    CopyParity.CNF.positiveClause,Function.comp_def]

theorem trace_positive_bags (p : SAT3) (zero : Bool)
    (bags : List (List (EmittedVertices p zero))) :
    (tracePositive p zero bags).bags = bags := by
  simp [tracePositive,formulaInstance]

theorem positive_edges (s : SAT3) (zero : Bool) :
    (positiveInstance s zero).clauses =
      (emitList (CanonicalTrace.source s) zero).map fun (u,v) => (⟨u,true⟩,⟨v,true⟩) :=
  trace_positive_clauses _ _ _

theorem positive_budget (s : SAT3) (zero : Bool) :
    (positiveInstance s zero).budget = (compile (CanonicalTrace.source s) zero).threshold :=
  rfl

theorem positive_shape (s : SAT3) (zero : Bool) :
    (positiveInstance s zero).Positive ∧ (positiveInstance s zero).UnitFree := by
  have hd := emitList_distinct (CanonicalTrace.source s) zero
  constructor
  · intro e he
    rw [positive_edges] at he
    obtain ⟨p,_,rfl⟩ := List.mem_map.mp he
    exact ⟨rfl,rfl⟩
  · intro e he
    rw [positive_edges] at he
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp he
    exact hd p (List.mem_toFinset.mpr hp)

theorem positive_correct (s : SAT3) (zero : Bool) :
    (positiveInstance s zero).yes (if zero then 0 else 1) ↔ SAT3Language s.word :=
  CanonicalTrace.positive s zero _

private theorem numbered_bags_cover {V : Type} {E : Finset (V × V)}
    (line : BagLine E) (number : V ≃ Fin n) :
    TwoCNFWidth.Covers (fun u v => (u,v) ∈ (orderedClauseList
      (CNFTrace.relabelEdges number.toEmbedding E)).toFinset)
      (fun i => (line.bags i).map number.toEmbedding) := by
  let renamed := line.rename number
  refine ⟨renamed.cover.vertex,?_ ,renamed.cover.interval⟩
  intro u v huv
  rw [orderedClauseList_graph] at huv
  obtain ⟨e,he,heq⟩ := mem_image.mp huv
  unfold orient at heq
  split at heq
  · cases heq
    exact renamed.cover.edge _ _ he
  · cases heq
    obtain ⟨i,ha,hb⟩ := renamed.cover.edge _ _ he
    exact ⟨i,hb,ha⟩

theorem positive_path (s : SAT3) (zero : Bool) : (positiveInstance s zero).ValidPath := by
  let p := CanonicalTrace.source s
  let d := actualLine p zero
  let e := numberOutput p zero
  let x := positiveInstance s zero
  have hb : x.bags = bagWords d e := trace_positive_bags _ _ _
  have hc : x.clauses = (emitList p zero).map (fun (u,v) => (⟨u,true⟩,⟨v,true⟩)) :=
    positive_edges _ _
  have hm (i : Fin x.bags.length) (v : Fin x.n) :
      v ∈ x.bags.get i ↔ v ∈ (d.bags ⟨i.val,by
        have h := i.isLt
        simpa [hb,bagWords] using h⟩).map e.toEmbedding := by
    rw [List.get_eq_getElem]
    simp [hb,bagWords]
  let cov := numbered_bags_cover d e
  have hlen : x.bags.length = d.count := by simp [hb,bagWords]
  let idx := finCongr hlen
  change x.ValidPath
  constructor
  · intro v
    obtain ⟨i,hi⟩ := cov.vertex v
    exact ⟨idx.symm i,(hm _ _).mpr (by simpa [idx,finCongr] using hi)⟩
  constructor
  · intro ce he
    rw [hc] at he
    obtain ⟨ed,ha,rfl⟩ := List.mem_map.mp he
    have hmem : ed ∈ (orderedClauseList
        (CNFTrace.relabelEdges e.toEmbedding (compile p zero).clauses)).toFinset := by
      apply List.mem_toFinset.mpr
      exact ha
    obtain ⟨i,hu,hv⟩ := cov.edge _ _ hmem
    exact ⟨idx.symm i,(hm _ _).mpr (by simpa [idx,finCongr] using hu),
      (hm _ _).mpr (by simpa [idx,finCongr] using hv)⟩
  · intro v i j k hij hjk hi hk
    exact (hm j v).mpr (cov.interval v (idx i) (idx j) (idx k) hij hjk
      ((hm i v).mp hi) ((hm k v).mp hk))

theorem positive_bag_bound (s : SAT3) (zero : Bool) (b : List (Fin (positiveInstance s zero).n))
    (hb : b ∈ (positiveInstance s zero).bags) :
    b.length ≤ (actualLine (CanonicalTrace.source s) zero).bagBound := by
  have he := trace_positive_bags (CanonicalTrace.source s) zero
      (bagWords (actualLine (CanonicalTrace.source s) zero) (numberOutput (CanonicalTrace.source s) zero))
  change b ∈ (tracePositive _ _ _).bags at hb
  rw [he] at hb
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hb
  simpa [Finset.length_sort] using (actualLine (CanonicalTrace.source s) zero).card_le i

theorem positive_serializes (s : SAT3) (zero : Bool) :
    let x := positiveInstance s zero
    x.ValidPath ∧ x.Positive ∧ x.UnitFree ∧
      (x.yes (if zero then 0 else 1) ↔ SAT3Language s.word) ∧
      ∃ t ≤ 6*x.word.length+2,
        (Program.primitive Emitter.serializer).Runs (Emitter.pathWire x) t x.word :=
  ⟨positive_path _ _, (positive_shape _ _).1, (positive_shape _ _).2,
    positive_correct _ _, Emitter.path_serializer _⟩

end WidthPaper.FinalEmitter
