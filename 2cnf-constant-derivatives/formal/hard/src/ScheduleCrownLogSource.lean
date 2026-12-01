import ScheduleCrownLog
import ScheduleCrownSource

set_option autoImplicit false

namespace WidthPaper.ReductionComplete.Normalize

open FinalHard.Blocks StackWire ReadTwo CNFTrace CNFCompiler

open private WidthPaper.ReductionComplete.Normalize.halfStore from ScheduleCrownLog

private abbrev logStore := WidthPaper.ReductionComplete.Normalize.halfStore

def crownLogAfter {d : Nat} (a : Bank d) : Block (d+14) :=
  let l := firstBanks d 12
  let r := nextBanks d 12
  (copyForward (l a) (r 0) (r 9)).seq (liftBlock r crownLog)

theorem crownLogAfter_runs {d : Nat} (a : Bank d) (s : Store d) (m : Nat) (num : s a = marks m) :
    ∃ t ≤ (11*m+5)*m+6*m+5,
      (crownLogAfter a).Run (twoStores s (fun _ : Bank 12 => [])) t
        (twoStores s (logStore 0 0 (Nat.clog 2 m))) := by
  let l := firstBanks d 12
  let r := nextBanks d 12
  let q : Store 12 := fun _ => []
  have diff : r 0 ≠ r 9 := fun e => (by decide : (0 : Bank 12) ≠ 9) (r.injective e)
  have A := copyForward_runs (l a) (r 0) (r 9) (bank_groups_disjoint _ _)
    (bank_groups_disjoint _ _) diff (twoStores s q) ((twoStores_right s q _).trans rfl)
  simp only [l,r,twoStores_left,twoStores_right,twoStores_put_next,num,show q 0 = [] from rfl,
    List.append_nil,marks_len] at A
  have fmt : put q 0 (marks m) = logStore m 0 0 := by
    funext j
    fin_cases j <;> rfl
  rw [fmt] at A
  obtain ⟨u,hu,B⟩ := crownLog_runs m 0
  rw [Nat.zero_add] at B
  exact ⟨_,by omega,Block.seq_run A (lift_next_run s B)⟩

abbrev crownWork (zero : Bool) := triangleWork zero+28

private def helpersBank (zero : Bool) : Bank (crownWork zero) :=
  nextBanks (triangleWork zero) 26 (firstBanks 12 12 7)

def crownLogSourceBlock (zero : Bool) : Block (crownWork zero+14) :=
  (liftBlock (firstBanks (crownWork zero) 12) (crownSourceBlock zero)).seq
    (crownLogAfter (helpersBank zero))

def crownLogSourceBudget (L : Nat) (zero : Bool) : Nat :=
  let M := 15*gateOrdinalEnvelope L+6
  crownSourceBudget L zero+((11*M+5)*M+6*M+5)

theorem crownLogSourceBudget_poly (zero : Bool) : StepPolynomial (fun L => crownLogSourceBudget L zero) := by
  let c := StepPolynomial.constant
  let M := ((c 15).mul ordinalPolynomial).add (c 6)
  let round := (((c 11).mul M).add (c 5)).mul M
  exact (crownSourceBudget_poly zero).add ((round.add ((c 6).mul M)).add (c 5))

set_option maxHeartbeats 2500000 in
/-- Compute the rectangle address width from the helper count produced
by the same execution on the original nondegenerate SAT word. -/
theorem crownLogSourceBlock_retainsDense_runs (s : SAT3) (zero : Bool) (live : CNFTrace.live (CanonicalTrace.source s)) :
    let pos := Nat.zero_lt_of_lt live.2
    let net := Emitter.scheduledNet (CanonicalTrace.source s) zero pos
    let w := net.inputs+net.gates.size
    let F := FinalEmitter.scheduledRawRows net
    let base := 3*(w+F.length)
    let m := base+padCount (base-net.inputs)-net.inputs
    ∃ t ≤ crownLogSourceBudget s.word.length zero, ∃ source : Store (rawRowsWork zero),
      let tri := twoStores (crossStore [] (triangleCrossWire w F) 0)
        (triangleStore 0 (w+F.length) (triangleInternalWire w F))
      let q := twoStores (twoStores source tri) (crownCountsResult base net.inputs)
      (crownLogSourceBlock zero).Run ((crownLogSourceBlock zero).machine.initial s.word).stack t
        (twoStores q (logStore 0 0 (Nat.clog 2 m))) ∧
      source (triangleRowsTape zero) = (numericCNFWire F).reverse ∧
      source (triangleWiresCount zero) = marks w ∧
      source (triangleDenseOrdinal zero) = marks (CanonicalTrace.source s).n := by
  dsimp only
  let pos := Nat.zero_lt_of_lt live.2
  let net := Emitter.scheduledNet (CanonicalTrace.source s) zero pos
  let w := net.inputs+net.gates.size
  let F := FinalEmitter.scheduledRawRows net
  let v := 3*(w+F.length)
  let m := v+padCount (v-net.inputs)-net.inputs
  let M := 15*gateOrdinalEnvelope s.word.length+6
  let tri := twoStores (crossStore [] (triangleCrossWire w F) 0)
    (triangleStore 0 (w+F.length) (triangleInternalWire w F))
  obtain ⟨u,hu,source,A,rows,wires,dense⟩ := crownSourceBlock_retainsDense_runs s zero live pos
  let z := twoStores (@twoStores (rawRowsWork zero) 26 source tri) (crownCountsResult v net.inputs)
  have ord : z (helpersBank zero) = marks m := by
    exact (twoStores_right _ _ _).trans ((twoStores_left _ _ _).trans rfl)
  obtain ⟨t,ht,B⟩ := crownLogAfter_runs (helpersBank zero) z m ord
  let blank : Store 12 := fun _ => []
  have first := lift_first_run blank A
  have init := @twoStores_initial (crownWork zero) 12 (crownSourceBlock zero) (crownLogSourceBlock zero) s.word
  rw [init] at first
  have run := Block.seq_run first B
  obtain ⟨vd,_,_⟩ := triangleSourceBounds s zero pos
  have pad : padCount (v-net.inputs) ≤ 3 := by
    unfold padCount
    split
    · decide
    · split <;> decide
  change v ≤ 15*gateOrdinalEnvelope s.word.length+3 at vd
  have fit : m ≤ M := by dsimp only [m,M]; omega
  have stepCap := Nat.mul_le_mul (show 11*m+5 ≤ 11*M+5 by omega) fit
  refine ⟨_,?_,source,run,rows,wires,dense⟩
  change u+t ≤ crownSourceBudget s.word.length zero+((11*M+5)*M+6*M+5)
  omega

theorem crownLogSourceBlock_runs (s : SAT3) (zero : Bool) (live : CNFTrace.live (CanonicalTrace.source s)) :
    let pos := Nat.zero_lt_of_lt live.2
    let net := Emitter.scheduledNet (CanonicalTrace.source s) zero pos
    let w := net.inputs+net.gates.size
    let F := FinalEmitter.scheduledRawRows net
    let base := 3*(w+F.length)
    let m := base+padCount (base-net.inputs)-net.inputs
    ∃ t ≤ crownLogSourceBudget s.word.length zero, ∃ q : Store (crownWork zero),
      (crownLogSourceBlock zero).Run ((crownLogSourceBlock zero).machine.initial s.word).stack t
        (twoStores q (logStore 0 0 (Nat.clog 2 m))) ∧
      q (helpersBank zero) = marks m := by
  obtain ⟨t,ht,z,run,_,_,_⟩ := crownLogSourceBlock_retainsDense_runs s zero live
  refine ⟨t,ht,_,run,?_⟩
  exact (twoStores_right _ _ _).trans ((twoStores_left _ _ _).trans rfl)

#print axioms crownLogAfter_runs
#print axioms crownLogSourceBlock_retainsDense_runs
#print axioms crownLogSourceBudget_poly
#print axioms crownLogSourceBlock_runs

end WidthPaper.ReductionComplete.Normalize

