import SignedMaximumDegree
import ScheduleLivePositiveFields
import ScheduleSignedRingsExact
import ScheduleCanonicalPositive

set_option autoImplicit false

namespace WidthPaper.ReductionComplete.Normalize

open FinalHard.Blocks StackWire ReadTwo CNFTrace CNFCompiler FinalTail SignedLift Emitter

private abbrev L := firstBanks 12 14

private def decodeScalarTable {d : Nat} (edgeWord : Bank d) : Block (d+14) :=
  (pullBackward edgeWord (0 : Bank 12) 11 9).seq
    (liftBlock (nextBanks d 12) convertScalarEdges)

private def loadAndSweep {d : Nat} (edges vertices : Bank d) : Block (d+30) :=
  (pullBackward edges (L 1) (L 6) (L 9)).seq
    ((pullBank vertices (L 0) (L 9)).seq
      (liftBlock (nextBanks d 28) maxDegreeBlock))

private def degreeAt {d : Nat} (edges vertices : Bank d) : Block (d+14+30) :=
  (liftBlock (firstBanks (d+14) 28) (decodeScalarTable edges)).seq
    (loadAndSweep (nextBanks d 12 8) (firstBanks d 12 vertices))

def degreeAtBank (d : Nat) : Bank (d+14+30) := nextBanks (d+14) 28 (L 3)

def degreeAtTail (M : Nat) : Nat :=
  let U := (52*M+61)*M+1
  9*M+3+U+(9*U+3)+(6*M+2)+(degreeSweepRate U M M+1)*M+1

theorem degreeAtTail_poly {f : Nat → Nat} (p : StepPolynomial f) :
    StepPolynomial (fun n => degreeAtTail (f n)) := by
  let c := StepPolynomial.constant
  let U := ((((c 52).mul p).add (c 61)).mul p).add (c 1)
  let S := (((c 6).mul U).add ((c 30).mul p)).add
    (((((c 36).mul p).add (c 168)).mul p).add (c 40))
  exact (((((((c 9).mul p).add (c 3)).add U).add (((c 9).mul U).add (c 3))).add
    (((c 6).mul p).add (c 2))).add (((S.add (c 1)).mul p))).add (c 1)

private theorem rowLengthBound (es : List EdgeIds) :
    ∀ row ∈ positiveRows es, row.length ≤ 3 := by
  intro row h
  obtain ⟨⟨u,v⟩,_,rfl⟩ := List.mem_map.mp h
  exact (show 2 ≤ 3 by decide)

private theorem rowValueBound (es : List EdgeIds) (M : Nat)
    (fit : ∀ e ∈ es, e.1 ≤ M ∧ e.2 ≤ M) :
    ∀ row ∈ positiveRows es, ∀ p ∈ row, p.1 ≤ M := by
  intro row h p hp
  obtain ⟨⟨u,v⟩,he,rfl⟩ := List.mem_map.mp h
  have cap := fit (u,v) he
  simp only [positiveRow,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl
  · exact cap.1
  · exact cap.2

private theorem loadAndSweep_runs {d : Nat} (q : Store d) (edges vertices : Bank d)
    (es : List EdgeIds) (N M : Nat) (readE : q edges = (positiveRowsWire es).reverse)
    (readN : q vertices = marks N) (bounds : ∀ e ∈ es, e.1 ≤ M ∧ e.2 ≤ M)
    (small : N ≤ M ∧ es.length ≤ M) :
    ∃ t ≤ 9*(positiveRowsWire es).length+3+(6*N+2)+
        (degreeSweepRate (positiveRowsWire es).length es.length M+1)*N+1,
      (loadAndSweep edges vertices).Run (twoStores q (fun _ : Bank 28 => [])) t
        (twoStores q (maxDegreeStore (positiveRowsWire es) 0 (degreeSweep (positiveRows es) N 0))) := by
  let w := positiveRowsWire es
  let a : Store 28 := fun _ => []
  let b := put a (L 1) w
  have A := pullBackward_runs edges (L 1) (L 6) (L 9) (by decide) (by decide) q a rfl rfl
  rw [readE,List.length_reverse,List.reverse_reverse,show a (L 1) = [] from rfl,List.append_nil] at A
  have B := pullBank_runs vertices (L 0) (L 9) (by decide) q b rfl
  have fmt : put b (L 0) (marks N) = maxDegreeStore w N 0 := by
    funext j
    fin_cases j <;> rfl
  simp only [readN,marks_len,show b (L 0) = [] from rfl,List.append_nil,fmt] at B
  obtain ⟨v,hv,C⟩ := maxDegreeBlock_runs (positiveRows es) N 0 M
    (rowLengthBound es) (rowValueBound es M bounds) ⟨small.1,Nat.zero_le M,by simpa [positiveRows] using small.2⟩
  change v ≤ (degreeSweepRate w.length (positiveRows es).length M+1)*N+1 at hv
  rw [show (positiveRows es).length = es.length by simp [positiveRows]] at hv
  refine ⟨(9*w.length+3)+((6*N+2)+v),by simpa only [w] using (show (9*w.length+3)+((6*N+2)+v) ≤ 9*w.length+3+(6*N+2)+(degreeSweepRate w.length es.length M+1)*N+1 by omega),
    Block.seq_run A (Block.seq_run B (lift_next_run q C))⟩

private theorem degreeAt_runs {d : Nat} (q : Store d) (edges vertices : Bank d)
    (es : List EdgeIds) (N M : Nat) (readE : q edges = (edgeFields es).reverse)
    (readN : q vertices = marks N) (bounds : ∀ e ∈ es, e.1 ≤ M ∧ e.2 ≤ M)
    (small : (edgeFields es).length ≤ M ∧ N ≤ M ∧ es.length ≤ M) :
    ∃ t ≤ degreeAtTail M,
      (degreeAt edges vertices).Run
        (@twoStores (d+14) 28 (@twoStores d 12 q (fun _ : Bank 12 => [])) (fun _ : Bank 28 => [])) t
        (@twoStores (d+14) 28 (@twoStores d 12 q (scalarEdgeStore [] (positiveRowsWire es).reverse))
          (maxDegreeStore (positiveRowsWire es) 0 (degreeSweep (positiveRows es) N 0))) := by
  let a : Store 12 := fun _ => []
  let b : Store 28 := fun _ => []
  let w := positiveRowsWire es
  have A := pullBackward_runs edges (0 : Bank 12) 11 9 (by decide) (by decide) q a rfl rfl
  have eA : put a 0 (edgeFields es) = scalarEdgeStore (edgeFields es) [] := by
    funext j
    fin_cases j <;> rfl
  simp only [readE,List.length_reverse,List.reverse_reverse,show a 0 = [] from rfl,List.append_nil,eA] at A
  obtain ⟨u,hu,B⟩ := convertScalarEdges_runs es [] M bounds
  rw [List.append_nil] at B
  let done := scalarEdgeStore [] w.reverse
  let U := (52*M+61)*M+1
  have uc : u ≤ U := hu.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ small.2.2) _)
  have reach : w.length ≤ u := by
    have h := grow_on_bank B 8
    change w.reverse.length ≤ [].length + u at h
    simpa only [List.length_reverse,List.length_nil,Nat.zero_add] using h
  obtain ⟨v,hv,C⟩ := loadAndSweep_runs (twoStores q done) (nextBanks d 12 8)
    (firstBanks d 12 vertices) es N M ((twoStores_right ..).trans rfl) ((twoStores_left ..).trans readN)
    bounds small.2
  have hRate : degreeSweepRate w.length es.length M ≤ degreeSweepRate U M M := by
    have b₁ := Nat.mul_le_mul_left 6 (reach.trans uc)
    have b₂ := Nat.mul_le_mul_left (36*M+168) small.2.2
    unfold degreeSweepRate
    omega
  have hProduct := Nat.mul_le_mul (Nat.add_le_add_right hRate 1) small.2.1
  have hN := Nat.mul_le_mul_left 6 small.2.1
  have hW := Nat.mul_le_mul_left 9 (reach.trans uc)
  have hE := Nat.mul_le_mul_left 9 small.1
  refine ⟨(9*(edgeFields es).length+3)+u+v,?_,?_⟩
  · change _ ≤ 9*M+3+U+(9*U+3)+(6*M+2)+(degreeSweepRate U M M+1)*M+1
    change v ≤ 9*w.length+3+(6*N+2)+(degreeSweepRate w.length es.length M+1)*N+1 at hv
    omega
  · exact Block.seq_run (lift_first_run b (Block.seq_run A (lift_next_run q B))) C

private theorem actualScalarEdges (x : PathInstance) (positive : x.Positive) :
    clauseFields (x.clauses.map rawPair) =
      edgeFields ((oldEdges x).map fun e => (e.1.val,e.2.val)) := by
  simp only [clauseFields,edgeFields,List.map_map,oldEdges,List.flatMap_map,Function.comp_def]
  apply congrArg scalarStream
  apply List.flatMap_congr
  intro c hc
  obtain ⟨a,b⟩ := positive c hc
  simp only [positiveClauseScalars,rawPair,rawLiteral,a,b]

abbrev liveDegreeWork (z : Bool) := positiveLiveDataWork z+14+30

def liveOldBank (z : Bool) (j : Bank (positiveLiveDataWork z)) : Bank (liveDegreeWork z) :=
  firstBanks (positiveLiveDataWork z+14) 28 (firstBanks (positiveLiveDataWork z) 12 j)

def liveNumericEdges (z : Bool) : Bank (liveDegreeWork z) :=
  nextBanks (positiveLiveDataWork z+14) 28 (L 1)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
def livePositiveDegreeBlock (z : Bool) : Block (liveDegreeWork z) :=
  let d := positiveLiveDataWork z
  let head : Block (d+14) :=
    @liftBlock d (d+14) (firstBanks d 12) (positiveLiveDataBlock z)
  let extended : Block (d+14+30) :=
    @liftBlock (d+14) (d+14+30) (firstBanks (d+14) 28) head
  @Block.seq (d+14+30) extended (@degreeAt d (positiveLiveEdges z) (positiveLiveDim z 12))

def liveDegreeBudget (L : Nat) (z : Bool) : Nat :=
  positiveLiveDataBudget L z + degreeAtTail (L+positiveLiveDataBudget L z)

theorem liveDegreeBudget_poly (z : Bool) : StepPolynomial (fun L => liveDegreeBudget L z) :=
  (positiveLiveDataBudget_poly z).add (degreeAtTail_poly
    (StepPolynomial.identity.add (positiveLiveDataBudget_poly z)))

private theorem degree_perm {N : Nat} {u v : List (Fin N × Fin N)} (h : u.Perm v) :
    SignedLift.maxDegree u = SignedLift.maxDegree v := by
  apply congrArg (fun f : Fin N → Nat => (Finset.univ : Finset (Fin N)).sup f)
  funext i
  unfold SignedLift.degree SignedLift.visits
  exact (List.Perm.flatMap_right _ h).countP_eq _

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
/-- On the original canonical live SAT word, a single bank machine builds the
checked positive graph and stores the true maximum degree of the actual signed
host ordering. Host ordering itself is not materialized by this routine;
the degree is independent of that permutation. -/
theorem livePositiveDegreeBlock_runs (s : SAT3) (z : Bool) (live : CNFTrace.live (CanonicalTrace.source s)) :
    ∃ x : PathInstance, checkedEmitter (CanonicalTrace.prune s) z false = some x ∧
      ∃ t ≤ liveDegreeBudget s.word.length z, ∃ q : Store (liveDegreeWork z),
        (livePositiveDegreeBlock z).Run ((livePositiveDegreeBlock z).machine.initial s.word).stack t q ∧
        q (liveOldBank z (positiveLiveDim z 12)) = marks x.n ∧
        q (liveOldBank z (positiveLiveDim z 13)) = marks x.budget ∧
        q (liveOldBank z (positiveLiveBags z)) = (bagTable (x.bags.map (List.map Fin.val))).reverse ∧
        q (liveNumericEdges z) = positiveRowsWire ((oldEdges x).map fun e => (e.1.val,e.2.val)) ∧
        ∀ p : x.ValidPath,
          q (degreeAtBank (positiveLiveDataWork z)) =
            marks (SignedLift.maxDegree (ordered (oldEdges x) (oldBagsOf x) (oldBagsOf_cover x p))) := by
  let p := CanonicalTrace.source s
  let pos := Nat.zero_lt_of_lt live.2
  let net := Emitter.scheduledNet p z pos
  let d := positiveLiveDataWork z
  let T := positiveLiveDataBudget s.word.length z
  let M := s.word.length+T
  obtain ⟨f,hf,t,ht,q,A,es,ec,bs,nv,nk,_,_⟩ := positiveLiveDataBlock_runs s z live
  let g := tailFields (rawLayoutOf (triangleInstance f 0)) net.inputs p.n z
  have inp : positiveInput (CanonicalTrace.prune s) z = .nontrivial p.n net := by
    change (if [] ∈ CNFTrace.normalized p then PositiveInput.fixed false else
      if h : 1 < (CNFTrace.normalized p).length then
        PositiveInput.nontrivial p.n (scheduledNet p z (Nat.zero_lt_of_lt h))
      else PositiveInput.fixed true) = _
    have noEmpty : [] ∉ CNFTrace.normalized p := live.1
    have long : 1 < (CNFTrace.normalized p).length := live.2
    rw [if_neg noEmpty,dif_pos long]
  obtain ⟨em,_⟩ := functional_tail inp hf
  obtain ⟨x,xf,checked,_⟩ := nontrivial_checker inp f hf
  have decoded : g.toInstance = some x := by
    simpa only [emitFunctional,em,Option.bind_some,if_false] using xf
  obtain ⟨hn,hk,he,hb⟩ := layout_fields_of_decode decoded
  have cert := checkedEmitter_sound checked
  have cap (j : Bank d) : (q j).length ≤ M := by
    have e := grow_on_bank A j
    refine e.trans (Nat.add_le_add ?_ ht)
    change (if j.val = 0 then s.word else []).length ≤ s.word.length
    split
    · exact le_rfl
    · exact Nat.zero_le _
  let rows := (oldEdges x).map fun e => (e.1.val,e.2.val)
  have edgeBank : q (positiveLiveEdges z) = (edgeFields rows).reverse := by
    change q (positiveLiveEdges z) = (clauseFields g.edges.toList).reverse at es
    rw [es,← he,actualScalarEdges x cert.2.2]
  have vertexBank : q (positiveLiveDim z 12) = marks x.n := nv.trans (congrArg marks hn.symm)
  have num : x.n ≤ M := by
    have H := cap (positiveLiveDim z 12)
    rw [vertexBank,marks_len] at H
    exact H
  have size : rows.length ≤ M := by
    have H := cap (positiveLiveEdgeCount z)
    change q (positiveLiveEdgeCount z) = marks g.edges.toList.length at ec
    rw [ec,marks_len,← he,List.length_map] at H
    simpa only [rows,oldEdges,List.length_map] using H
  have bound : ∀ e ∈ rows, e.1 ≤ M ∧ e.2 ≤ M := by
    intro e he
    obtain ⟨r,_,rfl⟩ := List.mem_map.mp he
    exact ⟨r.1.isLt.le.trans num,r.2.isLt.le.trans num⟩
  have wbound : (edgeFields rows).length ≤ M := by
    have H := cap (positiveLiveEdges z)
    rw [edgeBank,List.length_reverse] at H
    exact H
  obtain ⟨v,hv,B⟩ := degreeAt_runs q (positiveLiveEdges z) (positiveLiveDim z 12) rows x.n M
    edgeBank vertexBank bound ⟨wbound,num,size⟩
  let a : Store 12 := fun _ => []
  let b : Store 28 := fun _ => []
  let head : Block (d+14) := @liftBlock d (d+14) (firstBanks d 12) (positiveLiveDataBlock z)
  let extended : Block (d+14+30) := @liftBlock (d+14) (d+14+30) (firstBanks (d+14) 28) head
  have A' := @lift_first_run d 12 (positiveLiveDataBlock z) _ q t a A
  rw [@twoStores_initial d 12 (positiveLiveDataBlock z) head s.word] at A'
  have A'' := @lift_first_run (d+14) 28 head _ _ t b A'
  rw [@twoStores_initial (d+14) 28 head (livePositiveDegreeBlock z) s.word] at A''
  have run := @Block.seq_run (d+14+30) extended
    (@degreeAt d (positiveLiveEdges z) (positiveLiveDim z 12)) _ _ _ t v A'' B
  refine ⟨x,checked,t+v,Nat.add_le_add ht hv,_,run,?_,?_,?_,?_,fun path => ?_⟩
  · exact (twoStores_left ..).trans ((twoStores_left ..).trans vertexBank)
  · exact (twoStores_left ..).trans ((twoStores_left ..).trans (nk.trans (congrArg marks hk.symm)))
  · exact (twoStores_left ..).trans ((twoStores_left ..).trans
      (bs.trans (congrArg (fun v => (bagTable v).reverse) hb.symm)))
  · exact (twoStores_right ..).trans ((twoStores_left ..).trans rfl)
  · rw [degreeAtBank,twoStores_right,maxDegreeStore,twoStores_left,
      show (maxDegreeControl _ _ _ _) 3 = marks (degreeSweep (positiveRows rows) x.n 0) from rfl,
      exactMaximumOfRows (oldEdges x) (oldEdges_loopless x cert.2.1),
      degree_perm (ordered_perm ..)]

#print axioms liveDegreeBudget_poly
#print axioms livePositiveDegreeBlock_runs

end WidthPaper.ReductionComplete.Normalize
