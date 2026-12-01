import SchedulePositiveLiveData
import ScheduleAssembleLayout
import ScheduleBankCountSum
import ReductionSemantics

set_option autoImplicit false

namespace WidthPaper.ReductionComplete.Normalize

open FinalHard.Blocks StackWire ReadTwo CNFTrace CNFCompiler FinalTail Emitter

open private WidthPaper.ReductionComplete.Normalize.fieldAssemblyStore from ScheduleAssembleFields

abbrev liveFieldsWork (z : Bool) := positiveLiveDataWork z+2+14

private def liveFieldPlan (z : Bool) : List (FieldSource (positiveLiveDataWork z+2)) :=
  let d := positiveLiveDataWork z
  let a := firstBanks d 0
  layoutFieldSources (a (positiveLiveDim z 12)) (a (positiveLiveDim z 13)) (a (positiveLiveEdgeCount z))
    (a (positiveLiveEdges z)) (nextBanks d 0 0) (a (positiveLiveBags z))

private def liveDataCountBlock (z : Bool) : Block (positiveLiveDataWork z+2) :=
  let d := positiveLiveDataWork z
  let a : Block (d+2) := @liftBlock d (d+2) (firstBanks d 0) (positiveLiveDataBlock z)
  @Block.seq (d+2) a (sumBankCounts (positiveLiveBagParts z))

def liveFieldsBlock (z : Bool) : Block (liveFieldsWork z) :=
  let d := positiveLiveDataWork z
  let a : Block (liveFieldsWork z) :=
    @liftBlock (d+2) (liveFieldsWork z) (firstBanks (d+2) 12) (liveDataCountBlock z)
  @Block.seq (liveFieldsWork z) a (assembleFieldSources (liveFieldPlan z))

def liveFieldBudget (L : Nat) (z : Bool) : Nat :=
  let T := positiveLiveDataBudget L z
  let M := L+T
  T+(30*M+11)+(80*(5*M)+41)

theorem liveFieldBudget_poly (z : Bool) : StepPolynomial (fun L => liveFieldBudget L z) := by
  let T := positiveLiveDataBudget_poly z
  let M := StepPolynomial.identity.add T
  let c := StepPolynomial.constant
  exact (T.add (((c 30).mul M).add (c 11))).add (((c 80).mul ((c 5).mul M)).add (c 41))

def liveFieldsOutput (z : Bool) : Bank (liveFieldsWork z) :=
  nextBanks (positiveLiveDataWork z+2) 12 8

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3100000 in
theorem liveFieldsBlock_runs (s : SAT3) (z : Bool) (live : CNFTrace.live (CanonicalTrace.source s)) :
    ∃ x : PathInstance, checkedEmitter (CanonicalTrace.prune s) z false = some x ∧
      ∃ t ≤ liveFieldBudget s.word.length z, ∃ q : Store (liveFieldsWork z),
        (liveFieldsBlock z).Run ((liveFieldsBlock z).machine.initial s.word).stack t q ∧
        q (liveFieldsOutput z) = (scalarStream (pathScalars x)).reverse := by
  let p := CanonicalTrace.source s
  let pos := Nat.zero_lt_of_lt live.2
  let net := Emitter.scheduledNet p z pos
  let d := positiveLiveDataWork z
  let B := positiveLiveDataBlock z
  let T := positiveLiveDataBudget s.word.length z
  let M := s.word.length+T
  obtain ⟨f,hf,t,ht,q,A,es,ec,bs,nv,nk,well,total⟩ := positiveLiveDataBlock_runs s z live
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
  have cap (j : Bank d) : (q j).length ≤ M := by
    have e := grow_on_bank A j
    refine e.trans (Nat.add_le_add ?_ ht)
    change (if j.val = 0 then s.word else []).length ≤ s.word.length
    split
    · exact le_rfl
    · exact Nat.zero_le _
  obtain ⟨u,hu,C⟩ := sumBankCounts_runs (positiveLiveBagParts z) q M well (fun j _ => cap j)
  rw [total] at C
  let head := countSumStore g.bags.toList.length
  let q' : Store (d+2) := @twoStores d 0 q head
  have cap' : boundedStore q' (5*M) := by
    have le (j : Bank 0) : (head j).length ≤ 5*M := by
      have m : g.bags.toList.length ≤ 5*M := by
        rw [← total]
        simp only [positiveLiveBagParts,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
        have a := cap (positiveLiveBagBank z (positiveBagInput z (positiveTriangleEvents z)))
        have b := cap (positiveLiveBagBank z (positiveBagInput z (positiveTrianglePad z)))
        have c := cap (positiveLiveDim z 4)
        have h := cap (positiveLiveDim z 1)
        have k := cap (positiveLiveDim z 9)
        omega
      fin_cases j
      · change (marks g.bags.toList.length).length ≤ 5*M
        rwa [marks_len]
      · exact Nat.zero_le _
    exact boundedTwoStores (fun j => (cap j).trans (by omega)) le
  let a := firstBanks d 0
  obtain ⟨v,hv,D⟩ := @assembleLayoutFields_runs (d+2) q'
    (a (positiveLiveDim z 12)) (a (positiveLiveDim z 13)) (a (positiveLiveEdgeCount z))
    (a (positiveLiveEdges z)) (nextBanks d 0 0) (a (positiveLiveBags z)) g x decoded (5*M) cap'
    ((twoStores_left ..).trans nv) ((twoStores_left ..).trans nk) ((twoStores_left ..).trans ec)
    ((twoStores_right ..).trans rfl) ((twoStores_left ..).trans es) ((twoStores_left ..).trans bs)
  let R := liveDataCountBlock z
  let blank0 : Store 0 := fun _ => []
  let blank12 : Store 12 := fun _ => []
  have A' := @lift_first_run d 0 B _ q t blank0 A
  rw [@twoStores_initial d 0 B R s.word] at A'
  have S : R.Run (R.machine.initial s.word).stack (t+u) q' := Block.seq_run A' C
  have W := @lift_first_run (d+2) 12 R _ q' (t+u) blank12 S
  rw [@twoStores_initial (d+2) 12 R (liveFieldsBlock z) s.word] at W
  have run := Block.seq_run W D
  have lim : t+u+v ≤ liveFieldBudget s.word.length z := by
    change u ≤ (6*M+2)*5+1 at hu
    change t ≤ T at ht
    change _ ≤ T+(30*M+11)+(80*(5*M)+41)
    omega
  exact ⟨x,checked,_,lim,_,run,(twoStores_right ..).trans rfl⟩

#print axioms liveFieldsBlock_runs

end WidthPaper.ReductionComplete.Normalize
