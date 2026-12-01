import ScheduleTriangleSource

set_option autoImplicit false

namespace WidthPaper.ReductionComplete.Normalize

open ReadTwo CNFTrace CNFCompiler FinalHard.Blocks StackWire

open private WidthPaper.ReductionComplete.Normalize.truthAfter_runs from ScheduleTruthSource
open private WidthPaper.ReductionComplete.Normalize.trianglesAfter_runs from ScheduleTriangleSource

def seedInputOrdinal (zero : Bool) : Bank (entryWork zero+62) :=
  firstBanks (entryWork zero) 60 (seedBankRoute zero).fresh

def triangleInputOrdinal (zero : Bool) : Bank (rawRowsWork zero) :=
  firstBanks (entryWork zero+62) 12 (seedInputOrdinal zero)

def seedDenseOrdinal (zero : Bool) : Bank (entryWork zero+62) :=
  firstBanks (entryWork zero) 60 (seedBankRoute zero).remaining

def triangleDenseOrdinal (zero : Bool) : Bank (rawRowsWork zero) :=
  firstBanks (entryWork zero+62) 12 (seedDenseOrdinal zero)

set_option maxHeartbeats 3000000 in
theorem rawRowsWithDense_runs (s : SAT3) (zero : Bool)
    (h : CNFTrace.live (CanonicalTrace.source s)) (pos : 0 < (normalized (CanonicalTrace.source s)).length) :
    let net := Emitter.scheduledNet (CanonicalTrace.source s) zero pos
    ∃ t ≤ rawRowsBudget s.word.length zero, ∃ z : Store (entryWork zero+62),
      (rawRowsBlock zero).Run ((rawRowsBlock zero).machine.initial s.word).stack t
        (@twoStores (entryWork zero+62) 12 z (truthStreamStore [] ((numericCNFWire (FinalEmitter.scheduledRawRows net)).reverse)
          (net.inputs+net.gates.size) net.output)) ∧
        z (seedInputOrdinal zero) = marks (net.inputs+(seedBits zero).length) ∧
        z (seedDenseOrdinal zero) = marks (CanonicalTrace.source s).n := by
  dsimp only
  let net := Emitter.scheduledNet (CanonicalTrace.source s) zero pos
  let d := entryWork zero
  let w := nextBanks d 60 (scheduleBank 7)
  let i := firstBanks d 60 (seedBankRoute zero).fresh
  let o := nextBanks d 60 (scheduleBank 8)
  let M := gateOrdinalEnvelope s.word.length
  obtain ⟨u,hu,a,b,src,c,e,f,retainedDense⟩ := gateSourceBlock_retainsDense_runs s zero h pos
  let q := twoStores a (scheduleFrame b)
  have wire : q w = (gateStream net.gates.toList).reverse :=
    (twoStores_right a (scheduleFrame b) (scheduleBank 7)).trans
      ((twoStores_left b (fun _ : Bank 40 => []) 7).trans c)
  have pin : q o = marks net.output :=
    (twoStores_right a (scheduleFrame b) (scheduleBank 8)).trans
      ((twoStores_left b (fun _ : Bank 40 => []) 8).trans e)
  have count : q i = marks (net.inputs+(seedBits zero).length) := (twoStores_left a (scheduleFrame b) _).trans f
  have nn := sourceGateOrdinalCap s zero pos
  obtain ⟨out,cap⟩ := scheduledNetOperandBounds s zero pos
  have different : o ≠ w := fun x => (by decide : (7 : Bank 18) ≠ 8)
    (scheduleBank.injective ((nextBanks d 60).injective x)).symm
  obtain ⟨t,ht,run⟩ := WidthPaper.ReductionComplete.Normalize.truthAfter_runs zero w i o q net M wire count pin (bank_groups_disjoint _ _) different nn out cap
  let blank : Store 12 := fun _ => []
  have begin := lift_first_run blank src
  have init : twoStores ((gateSourceBlock zero).machine.initial s.word).stack blank =
      ((rawRowsBlock zero).machine.initial s.word).stack :=
    twoStores_initial (gateSourceBlock zero) (rawRowsBlock zero) s.word
  rw [init] at begin
  have result := Block.seq_run begin run
  have len := grow_on_bank src w
  have start : ((gateSourceBlock zero).machine.initial s.word).stack w = [] := rfl
  change (q w).length ≤ (((gateSourceBlock zero).machine.initial s.word).stack w).length+u at len
  rw [wire,start,List.length_reverse,List.length_nil,Nat.zero_add] at len
  have g : net.gates.size ≤ M := by change net.inputs+net.gates.size ≤ M at nn; omega
  have pad := Nat.mul_le_mul_left (110*M+167) g
  refine ⟨u+t,?_,put q w [],result,?_,?_⟩
  ·
    change t ≤ 3*(gateStream net.gates.toList).length+12*M+80+
      ((110*M+167)*net.gates.size+55*M+42) at ht
    change _ ≤ gateSourceBudget s.word.length zero+3*gateSourceBudget s.word.length zero+12*M+80+
      ((110*M+167)*M+55*M+42)
    omega
  · have diff : i ≠ w := bank_groups_disjoint _ _
    exact (put_other _ diff _).trans count
  · have diff : seedDenseOrdinal zero ≠ w := bank_groups_disjoint _ _
    exact (put_other _ diff _).trans ((twoStores_left a (scheduleFrame b) _).trans retainedDense)

theorem rawRowsWithInputs_runs (s : SAT3) (zero : Bool)
    (h : CNFTrace.live (CanonicalTrace.source s))
    (pos : 0 < (normalized (CanonicalTrace.source s)).length) :
    let net := Emitter.scheduledNet (CanonicalTrace.source s) zero pos
    ∃ t ≤ rawRowsBudget s.word.length zero, ∃ z : Store (entryWork zero+62),
      (rawRowsBlock zero).Run ((rawRowsBlock zero).machine.initial s.word).stack t
        (@twoStores (entryWork zero+62) 12 z (truthStreamStore [] ((numericCNFWire (FinalEmitter.scheduledRawRows net)).reverse)
          (net.inputs+net.gates.size) net.output)) ∧
        z (seedInputOrdinal zero) = marks (net.inputs+(seedBits zero).length) := by
  obtain ⟨t,ht,z,run,inputs,_⟩ := rawRowsWithDense_runs s zero h pos
  exact ⟨t,ht,z,run,inputs⟩


set_option maxHeartbeats 3000000 in
/-- The raw SAT word reaches both physical edge words of the base graph.
This endpoint retains the two edge sections separately. -/
theorem triangleWithDense_runs (s : SAT3) (zero : Bool) (live : CNFTrace.live (CanonicalTrace.source s))
    (pos : 0 < (normalized (CanonicalTrace.source s)).length) :
    let net := Emitter.scheduledNet (CanonicalTrace.source s) zero pos
    let w := net.inputs+net.gates.size
    let F := FinalEmitter.scheduledRawRows net
    ∃ t ≤ triangleSourceBudget s.word.length zero, ∃ z : Store (rawRowsWork zero),
      (triangleSourceBlock zero).Run ((triangleSourceBlock zero).machine.initial s.word).stack t
        (@twoStores (rawRowsWork zero) 26 z (twoStores (crossStore [] (triangleCrossWire w F) 0)
          (triangleStore 0 (w+F.length) (triangleInternalWire w F)))) ∧
        z (triangleRowsTape zero) = (numericCNFWire F).reverse ∧ z (triangleWiresCount zero) = marks w ∧
        z (triangleInputOrdinal zero) = marks (net.inputs+(seedBits zero).length) ∧
        z (triangleDenseOrdinal zero) = marks (CanonicalTrace.source s).n := by
  dsimp only
  let net := Emitter.scheduledNet (CanonicalTrace.source s) zero pos
  let n := net.inputs+net.gates.size
  let F := FinalEmitter.scheduledRawRows net
  let wire := numericCNFWire F
  let a := nextBanks (entryWork zero+62) 12
  let M := 15*gateOrdinalEnvelope s.word.length+3
  obtain ⟨u,hu,z,run,inputs,dense⟩ := rawRowsWithDense_runs s zero live pos
  let s₁ := truthStreamStore [] wire.reverse n net.output
  let q := twoStores z s₁
  have src : q (a 8) = wire.reverse := (twoStores_right z s₁ 8).trans rfl
  have size : q (a 5) = marks n := (twoStores_right z s₁ 5).trans rfl
  obtain ⟨c,e,f⟩ := triangleSourceBounds s zero pos
  have le : ∀ r ∈ F, ∀ p ∈ r, p.1 ≤ M := by
    intro r hr p hp
    have lt : p.1 < n := f r hr p hp
    change 3*(n+F.length) ≤ M at c
    omega
  obtain ⟨v,hv,last⟩ := WidthPaper.ReductionComplete.Normalize.trianglesAfter_runs (a 8) (a 5) q n F M src size c e le
  let blank : Store 26 := fun _ => []
  have first := lift_first_run blank run
  have start : twoStores ((rawRowsBlock zero).machine.initial s.word).stack blank =
      ((triangleSourceBlock zero).machine.initial s.word).stack :=
    twoStores_initial (rawRowsBlock zero) (triangleSourceBlock zero) s.word
  rw [start] at first
  have grow := grow_on_bank run (a 8)
  change (q (a 8)).length ≤ (((rawRowsBlock zero).machine.initial s.word).stack (a 8)).length+u at grow
  rw [src,show ((rawRowsBlock zero).machine.initial s.word).stack (a 8) = [] from rfl,
    List.length_reverse,List.length_nil,Nat.zero_add] at grow
  refine ⟨u+v,?_,q,Block.seq_run first last,src,size,?_,?_⟩
  ·
    change u+v ≤ rawRowsBudget s.word.length zero +9*rawRowsBudget s.word.length zero+6*M+5+
      triangleEdgeBudget M
    change v ≤ 9*wire.length+6*M+5+triangleEdgeBudget M at hv
    omega
  · exact (twoStores_left z s₁ _).trans inputs
  · exact (twoStores_left z s₁ _).trans dense

theorem triangleWithInputs_runs (s : SAT3) (zero : Bool) (live : CNFTrace.live (CanonicalTrace.source s))
    (pos : 0 < (normalized (CanonicalTrace.source s)).length) :
    let net := Emitter.scheduledNet (CanonicalTrace.source s) zero pos
    let w := net.inputs+net.gates.size
    let F := FinalEmitter.scheduledRawRows net
    ∃ t ≤ triangleSourceBudget s.word.length zero, ∃ z : Store (rawRowsWork zero),
      (triangleSourceBlock zero).Run ((triangleSourceBlock zero).machine.initial s.word).stack t
        (@twoStores (rawRowsWork zero) 26 z (twoStores (crossStore [] (triangleCrossWire w F) 0)
          (triangleStore 0 (w+F.length) (triangleInternalWire w F)))) ∧
        z (triangleRowsTape zero) = (numericCNFWire F).reverse ∧ z (triangleWiresCount zero) = marks w ∧
        z (triangleInputOrdinal zero) = marks (net.inputs+(seedBits zero).length) := by
  obtain ⟨t,ht,z,run,rows,wires,inputs,_⟩ := triangleWithDense_runs s zero live pos
  exact ⟨t,ht,z,run,rows,wires,inputs⟩


#print axioms rawRowsWithDense_runs
#print axioms triangleWithDense_runs
#print axioms rawRowsWithInputs_runs
#print axioms triangleWithInputs_runs

end WidthPaper.ReductionComplete.Normalize

