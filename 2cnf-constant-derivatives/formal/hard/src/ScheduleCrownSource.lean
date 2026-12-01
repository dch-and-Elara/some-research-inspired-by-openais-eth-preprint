import ScheduleCrownCounts
import ScheduleSourceCounts

set_option autoImplicit false

namespace WidthPaper.ReductionComplete.Normalize

open ReadTwo CNFTrace CNFCompiler FinalHard.Blocks StackWire

private def removeSuffix (n : Nat) : Block 12 :=
  (pushMarks 6 n).seq (subtract 4 6)

private theorem removeSuffix_runs (s : Store 12) (n input : Nat)
    (w : s 4 = marks (input+n)) (empty : s 6 = []) :
    (removeSuffix n).Run s (5*n+2) (put s 4 (marks input)) := by
  let q := put s 6 (marks n)
  have A := pushMarks_run (6 : Bank 12) n s
  rw [empty,List.append_nil] at A
  have unchanged : q 4 = marks (input+n) := (put_other _ (by decide) _).trans w
  have B := subtract_run (a := (4 : Bank 12)) (b := 6) (by decide) q (input+n) n unchanged (put_here ..)
  rw [Nat.add_sub_cancel] at B
  have fmt : put (put q 4 (marks input)) 6 [] = put s 4 (marks input) := by
    funext j
    by_cases h : j = 4
    · subst j
      rfl
    · by_cases e : j = 6
      · subst j
        simpa only [put_here,put_other _ (by decide : (6 : Bank 12) ≠ 4)] using empty.symm
      · simp only [put_other _ h,put_other _ e,q]
  rw [fmt] at B
  have time : 2*n+1+(3*n+1) = 5*n+2 := by omega
  exact time ▸ Block.seq_run A B

private def crownDimBank := firstBanks 12 12

def crownCountsAfter {d : Nat} (a b : Bank d) (extra : Nat) : Block (d+28) :=
  let l := firstBanks d 26
  let r := nextBanks d 26
  let q := crownDimBank
  (copyForward (l a) (r (q 3)) (r (q 9))).seq
    ((copyForward (l b) (r (q 4)) (r (q 9))).seq
      ((liftBlock r (liftBlock q (removeSuffix extra))).seq (liftBlock r crownCountsBlock)))

theorem crownCountsAfter_runs {d : Nat} (a b : Bank d) (s : Store d) (base inputs extra : Nat)
    (x : s a = marks base) (y : s b = marks (inputs+extra)) :
    ∃ t ≤ 33*base+24*inputs+11*extra+73,
      (crownCountsAfter a b extra).Run (twoStores s (fun _ : Bank 26 => [])) t
        (twoStores s (crownCountsResult base inputs)) := by
  let l := firstBanks d 26
  let r := nextBanks d 26
  let q := crownDimBank
  let s₀ : Store 26 := fun _ => []
  let s₁ := put s₀ (q 3) (marks base)
  let s₂ := put s₁ (q 4) (marks (inputs+extra))
  have h₃ : r (q 3) ≠ r (q 9) := fun h => (by decide : (3 : Bank 12) ≠ 9) (q.injective (r.injective h))
  have h₄ : r (q 4) ≠ r (q 9) := fun h => (by decide : (4 : Bank 12) ≠ 9) (q.injective (r.injective h))
  have A := copyForward_runs (l a) (r (q 3)) (r (q 9)) (bank_groups_disjoint _ _)
    (bank_groups_disjoint _ _) h₃ (twoStores s s₀) ((twoStores_right s s₀ _).trans rfl)
  have B := copyForward_runs (l b) (r (q 4)) (r (q 9)) (bank_groups_disjoint _ _)
    (bank_groups_disjoint _ _) h₄ (twoStores s s₁) ((twoStores_right s s₁ _).trans rfl)
  dsimp only [l,r] at A B
  simp only [twoStores_left,twoStores_right,twoStores_put_next,x,y,show s₀ (q 3) = [] from rfl,
    show s₁ (q 4) = [] from rfl,List.append_nil,marks_len] at A B
  let front : Store 12 := fun j =>
    if j = 3 then marks base else if j = 4 then marks (inputs+extra) else []
  have initial : s₂ = twoStores front (padStore 0 0) := by
    funext j
    fin_cases j <;> rfl
  have eq : twoStores (put front 4 (marks inputs)) (padStore 0 0) = crownCountsInput base inputs := by
    funext j
    fin_cases j <;> rfl
  have rem := lift_first_run (padStore 0 0) (removeSuffix_runs front extra inputs rfl rfl)
  rw [eq,← initial] at rem
  have C := lift_next_run s rem
  obtain ⟨u,hu,D⟩ := crownCountsBlock_runs base inputs
  have run := Block.seq_run A (Block.seq_run B (Block.seq_run C (lift_next_run s D)))
  exact ⟨_,by omega,run⟩

abbrev triangleWork (zero : Bool) := rawRowsWork zero+28

private def baseOrdinal (zero : Bool) : Bank (triangleWork zero) :=
  nextBanks (rawRowsWork zero) 26 (nextBanks 12 12 3)

private def publicOrdinal (zero : Bool) : Bank (triangleWork zero) :=
  firstBanks (rawRowsWork zero) 26 (triangleInputOrdinal zero)

def crownSourceBlock (zero : Bool) : Block (triangleWork zero+28) :=
  (liftBlock (firstBanks (triangleWork zero) 26) (triangleSourceBlock zero)).seq
    (crownCountsAfter (baseOrdinal zero) (publicOrdinal zero) (seedBits zero).length)

def crownSourceBudget (L : Nat) (zero : Bool) : Nat :=
  let M := 15*gateOrdinalEnvelope L+3
  triangleSourceBudget L zero+57*M+205

set_option maxHeartbeats 4000000 in
/-- Same execution from the original SAT word through the gate stream,
triangle edges, and the first crown's padded vertex and helper counts. -/
theorem crownSourceBlock_retainsDense_runs (s : SAT3) (zero : Bool) (live : CNFTrace.live (CanonicalTrace.source s))
    (pos : 0 < (normalized (CanonicalTrace.source s)).length) :
    let net := Emitter.scheduledNet (CanonicalTrace.source s) zero pos
    let w := net.inputs+net.gates.size
    let F := FinalEmitter.scheduledRawRows net
    ∃ t ≤ crownSourceBudget s.word.length zero, ∃ z : Store (rawRowsWork zero),
      (crownSourceBlock zero).Run ((crownSourceBlock zero).machine.initial s.word).stack t
        (@twoStores (triangleWork zero) 26
          (@twoStores (rawRowsWork zero) 26 z (twoStores (crossStore [] (triangleCrossWire w F) 0)
            (triangleStore 0 (w+F.length) (triangleInternalWire w F))))
          (crownCountsResult (3*(w+F.length)) net.inputs)) ∧
        z (triangleRowsTape zero) = (numericCNFWire F).reverse ∧
        z (triangleWiresCount zero) = marks w ∧
        z (triangleDenseOrdinal zero) = marks (CanonicalTrace.source s).n := by
  dsimp only
  let net := Emitter.scheduledNet (CanonicalTrace.source s) zero pos
  let w := net.inputs+net.gates.size
  let F := FinalEmitter.scheduledRawRows net
  let tri := triangleStore 0 (w+F.length) (triangleInternalWire w F)
  let cross := crossStore [] (triangleCrossWire w F) 0
  let blank : Store 26 := fun _ => []
  obtain ⟨u,hu,z,A,rows,wires,inputs,dense⟩ := triangleWithDense_runs s zero live pos
  let q := twoStores z (twoStores cross tri)
  have x : q (baseOrdinal zero) = marks (3*(w+F.length)) :=
    (twoStores_right z (twoStores cross tri) _).trans ((twoStores_right cross tri 3).trans rfl)
  have y : q (publicOrdinal zero) = marks (net.inputs+(seedBits zero).length) :=
    (twoStores_left z (twoStores cross tri) _).trans inputs
  obtain ⟨v,hv,B⟩ := crownCountsAfter_runs (baseOrdinal zero) (publicOrdinal zero) q (3*(w+F.length))
    net.inputs (seedBits zero).length x y
  have start := @twoStores_initial (triangleWork zero) 26 (triangleSourceBlock zero) (crownSourceBlock zero) s.word
  have full := lift_first_run blank A
  rw [start] at full
  have all := Block.seq_run full B
  obtain ⟨h,_,_⟩ := triangleSourceBounds s zero pos
  let M := 15*gateOrdinalEnvelope s.word.length+3
  change 3*(w+F.length) ≤ M at h
  have n : net.inputs ≤ w := Nat.le_add_right _ _
  have extra : (seedBits zero).length ≤ 12 := by cases zero <;> decide
  refine ⟨_,?_,z,all,rows,wires,dense⟩
  change u+v ≤ triangleSourceBudget s.word.length zero+57*M+205
  omega

theorem crownSourceBlock_runs (s : SAT3) (zero : Bool) (live : CNFTrace.live (CanonicalTrace.source s))
    (pos : 0 < (normalized (CanonicalTrace.source s)).length) :
    let net := Emitter.scheduledNet (CanonicalTrace.source s) zero pos
    let w := net.inputs+net.gates.size
    let F := FinalEmitter.scheduledRawRows net
    ∃ t ≤ crownSourceBudget s.word.length zero, ∃ z : Store (rawRowsWork zero),
      (crownSourceBlock zero).Run ((crownSourceBlock zero).machine.initial s.word).stack t
        (@twoStores (triangleWork zero) 26
          (@twoStores (rawRowsWork zero) 26 z (twoStores (crossStore [] (triangleCrossWire w F) 0)
            (triangleStore 0 (w+F.length) (triangleInternalWire w F))))
          (crownCountsResult (3*(w+F.length)) net.inputs)) := by
  obtain ⟨t,ht,z,run,_,_,_⟩ := crownSourceBlock_retainsDense_runs s zero live pos
  exact ⟨t,ht,z,run⟩

theorem crownSourceBudget_poly (zero : Bool) : StepPolynomial (fun L => crownSourceBudget L zero) := by
  let c := StepPolynomial.constant
  have M := ((c 15).mul ordinalPolynomial).add (c 3)
  exact (((triangleSourceBudget_poly zero).add ((c 57).mul M)).add (c 205))

#print axioms crownCountsAfter_runs
#print axioms crownSourceBlock_retainsDense_runs
#print axioms crownSourceBlock_runs
#print axioms crownSourceBudget_poly

end WidthPaper.ReductionComplete.Normalize

