import ScheduleEdgeLexExact
import ScheduleEdgeLexLoad
import SchedulePositiveTailEdges
import ReductionPositive

set_option autoImplicit false

namespace WidthPaper.ReductionComplete.Normalize

open ReadTwo FinalHard.Blocks StackWire CNFTrace CNFCompiler Emitter FinalTail

open private WidthPaper.ReductionComplete.Normalize.positiveEdgeBank from SchedulePositiveEdgeSource
open private WidthPaper.Emitter.finiteGraph from FunctionalEmitter
open private WidthPaper.FinalEmitter.finite_graph_of_bounds from FiniteGateRows

private abbrev rawEdgeBank := WidthPaper.ReductionComplete.Normalize.positiveEdgeBank

private theorem distinctSources (zero : Bool) : rawEdgeBank zero ≠ positiveRetainedField zero 12 :=
  (bank_groups_disjoint _ _).symm

def positiveSortedBlock (zero : Bool) : Block (positiveEdgeWork zero+32) :=
  let d := positiveEdgeWork zero
  (liftBlock (sortedOld d) (positiveEdgeSourceBlock zero)).seq
    ((loadLexFrame (rawEdgeBank zero) (positiveRetainedField zero 12)).seq
      (liftBlock (sortedNew d) edgeLexAll))

def positiveSortedBudget (L : Nat) (zero : Bool) : Nat :=
  positiveEdgeBudget L zero + sortedExtraBudget (L+positiveEdgeBudget L zero)

theorem positiveSortedBudget_poly (zero : Bool) : StepPolynomial (fun L => positiveSortedBudget L zero) := by
  let T := positiveEdgeBudget_poly zero
  exact T.add (sortedExtraBudget_poly (StepPolynomial.identity.add T))

def clauseFields (es : List RawEdge) : Word :=
  scalarStream (es.flatMap fun e => [.inl e.1.2,.inr e.1.1,.inl e.2.2,.inr e.2.1])

private theorem clauseFields_of_ids (es : List EdgeIds) :
    clauseFields (es.map edgeOfIds) = edgeFields es := by
  simp only [clauseFields,edgeFields,List.flatMap_map,edgeOfIds]
  rfl

private theorem tail_vertexCount (g : RawLayout) (i n : Nat) (z : Bool) (h : 3*i ≤ g.n) :
    let a := g.n+padding g i
    let m := a-i
    (tailFields g i n z).n =
      a+payloadSize z n+m+(3+6*Nat.clog 2 m)+payloadSize z (2*m+n)+(3+6*Nat.clog 2 m) := by
  dsimp only
  unfold tailFields
  dsimp only
  rw [List.length_cons,bitRects_length,List.length_range,
    helperIds_length (h.trans (Nat.le_add_right _ _))]
  omega

private theorem bitCapacity {k : Nat} {B : Block k} {s : Store k} {w : Word} {u : Nat}
    (A : B.Run (B.machine.initial w).stack u s) (j : Bank k) : (s j).length ≤ w.length+u := by
  have le : ((B.machine.initial w).stack j).length ≤ w.length := by
    change (if j.val = 0 then w else []).length ≤ w.length
    split
    · exact le_rfl
    · exact Nat.zero_le _
  exact (grow_on_bank A j).trans (Nat.add_le_add_right le u)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4500000 in
/-- Starting at the original canonical live input, the machine emits every
raw positive edge, sorts and deduplicates the whole tape, and counts the
actual records. The count and serializer fields are retained in banks. -/
theorem positiveSortedBlock_runs (s : SAT3) (zero : Bool) (live : CNFTrace.live (CanonicalTrace.source s)) :
    let net := Emitter.scheduledNet (CanonicalTrace.source s) zero (Nat.zero_lt_of_lt live.2)
    let w := net.inputs+net.gates.size
    let F := FinalEmitter.scheduledRawRows net
    ∃ f : WireCNF w, WidthPaper.Emitter.finiteGraph w F = some f ∧
      ∃ t ≤ positiveSortedBudget s.word.length zero,
      ∃ q : Store (positiveEdgeWork zero+32),
        let x := tailFields (rawLayoutOf (triangleInstance f 0)) net.inputs (CanonicalTrace.source s).n zero
        (positiveSortedBlock zero).Run ((positiveSortedBlock zero).machine.initial s.word).stack t q ∧
        q (sortedNew (positiveEdgeWork zero) (lexMain (lexControl 5))) = marks x.edges.toList.length ∧
        q (sortedNew (positiveEdgeWork zero) (lexMain (lexControl 8))) = (clauseFields x.edges.toList).reverse := by
  dsimp only
  let d := positiveEdgeWork zero
  let p := CanonicalTrace.source s
  let pos := Nat.zero_lt_of_lt live.2
  let net := Emitter.scheduledNet p zero pos
  let w := net.inputs+net.gates.size
  let F := FinalEmitter.scheduledRawRows net
  let i := net.inputs
  let n := p.n
  let base := 3*(w+F.length)
  let a := base+padCount (base-i)
  let m := a-i
  let M := s.word.length+positiveEdgeBudget s.word.length zero
  obtain ⟨f,hf,rows⟩ := WidthPaper.FinalEmitter.finite_graph_of_bounds w F (triangleSourceBounds s zero pos).2.2
  let v := triangleInstance f 0
  let g := rawLayoutOf v
  let x := tailFields g i n zero
  let raw := positiveRawEdges g i n zero
  let es := raw.map edgeIds
  let N := x.n
  let out := lexEdges es 0 N N
  have sizeF : f.length = F.length := by simpa using congrArg List.length rows
  have ng : g.n = base := congrArg (fun k => 3*(w+k)) sizeF
  have iw : i ≤ w := Nat.le_add_right _ _
  have hi : 3*i ≤ g.n := by rw [ng]; dsimp only [base]; omega
  have edgeSpec : numericTriangleEdges w F = g.edges.toList.map (fun e => [e.1,e.2]) := by
    rw [← rows,numericTriangleEdges_exact]
    simp only [g,v,rawLayoutOf,List.toList_toArray,List.map_map,Function.comp_def]
    rfl
  have dim : (crownOffsetResult a m n (Nat.clog 2 m) zero) 12 = marks N := by
    have h := tail_vertexCount g i n zero hi
    rw [padding_eq,ng] at h
    change N = _ at h
    exact congrArg marks h.symm
  have rawAt (e : RawEdge) (he : e ∈ raw) : e ∈ x.edges.toList := by
    rw [positiveRawEdges_ordered]
    exact (mem_orderedEdges ..).mpr he
  have shp := triangle_shape f 0
  have signs (e : RawEdge) (he : e ∈ raw) : e.1.2 = true ∧ e.2.2 = true :=
    (tail_positive g i n zero (raw_positive shp.1 shp.2) hi e (rawAt e he)).1
  have below (e : RawEdge) (he : e ∈ raw) : e.1.1 < N ∧ e.2.1 < N :=
    (tail_bounded g i n zero (raw_of_instance_bounded v) hi).1 e (rawAt e he)
  have bounded : ∀ e ∈ es, e.1 ≤ N ∧ e.2 ≤ N := by
    intro e he
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp he
    exact ⟨(below r hr).1.le,(below r hr).2.le⟩
  obtain ⟨t,ht,q,A,edges,dimRead⟩ := positiveEdgeSourceBlock_runs s zero live
  have ew : q (rawEdgeBank zero) = (positiveRowsWire es).reverse := by
    rw [positiveRowsWire_of_raw raw signs,edges,positiveEdgeWord_exact w i n F zero g ng edgeSpec iw]
  have nv : q (positiveRetainedField zero 12) = marks N := (dimRead 12).trans dim
  have ncap := (bitCapacity A (positiveRetainedField zero 12)).trans (Nat.add_le_add_left ht _)
  rw [nv,marks_len] at ncap
  have wcap := (bitCapacity A (rawEdgeBank zero)).trans (Nat.add_le_add_left ht _)
  rw [ew,List.length_reverse] at wcap
  obtain ⟨u,hu,B⟩ := sortLoadedEdges_runs q (rawEdgeBank zero) (positiveRetainedField zero 12)
    (distinctSources zero) es N M ew nv ncap wcap bounded
  let z := edgeLexFrame (positiveRowsWire es) 0 0 N 0 out.length N (edgeFields out).reverse
  let final := twoStores (put q (rawEdgeBank zero) []) z
  have source := lift_first_run (fun _ : Bank 30 => []) A
  rw [@twoStores_initial d 30 (positiveEdgeSourceBlock zero) (positiveSortedBlock zero) s.word] at source
  have run := Block.seq_run source B
  have eq : out.map edgeOfIds = x.edges.toList :=
    (lexEdges_orderedEdges raw N signs below).trans (positiveRawEdges_ordered g i n zero).symm
  have count : out.length = x.edges.toList.length := by simpa only [List.length_map] using congrArg List.length eq
  refine ⟨f,hf,t+u,Nat.add_le_add ht hu,final,run,?_,?_⟩
  · unfold final sortedNew
    rw [twoStores_right]
    change marks out.length = _
    rw [count]
  · unfold final sortedNew
    rw [twoStores_right]
    change (edgeFields out).reverse = _
    rw [← eq,clauseFields_of_ids]

#print axioms positiveSortedBudget_poly
#print axioms positiveSortedBlock_runs

end WidthPaper.ReductionComplete.Normalize

