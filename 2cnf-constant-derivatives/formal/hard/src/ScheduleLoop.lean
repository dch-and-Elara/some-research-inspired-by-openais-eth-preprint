import ScheduleVariable

set_option autoImplicit false

namespace WidthPaper.ReductionComplete.Normalize

open ReadTwo CNFCompiler CNFTrace FinalHard.Blocks StackWire

def variableBudget (zero : Bool) : Nat → Nat → Nat → Nat → Nat → Nat :=
  if zero then variableZeroBudget else variableOneBudget

def variableBlock (zero : Bool) : Block 60 :=
  if zero then scheduleZeroVariable else scheduleOneVariable

def scheduleScan (zero : Bool) : Block 60 :=
  Block.loop (nonempty (scheduleBank 15)) ((variableBlock zero).seq scheduleAdvance)

def scanEnvelope (L base k rows : Nat) (zero : Bool) (count M : Nat) : Nat :=
  (variableBudget zero L base k rows M+5)*count+1

def selectorRank {I : Type} (r : Register I) (f : I → Nat) (m : Nat) : Word :=
  marks (Emitter.registerNumber f m r)

structure ScanStore {I : Type} (s : SAT3) (number : I → Nat) (inputs base index rest tag : Nat)
    (old : Table I) (prod omitted right : Register I) (q : Store 18) : Prop where
  rows : q 0 = paddedAddressWord s
  bits : q 1 = List.replicate (addressWidth (CanonicalTrace.source s)) false
  pin : q 2 = marks base
  indexWord : q 3 = marks index
  pos : q 4 = marks (2*index)
  neg : q 5 = marks (2*index+1)
  next : q 6 = marks (inputs+old.length)
  wire : q 7 = scheduleWire number inputs old
  prodReg : q 10 = selectorRank prod number inputs
  omittedReg : q 11 = selectorRank omitted number inputs
  rightReg : q 12 = selectorRank right number inputs
  fuel : q 15 = marks rest
  trueBit : q 16 = [true]
  falseBit : q 17 = [false]
  tagOn : q 18 = marks tag
  scratch : q 19 = []

def scanned {I : Type} {n k : Nat} (zero : Bool) (p : Pins I n k)
    (rows : Fin (2^k) → Finset (Fin n × Bool)) (xs : List (Fin n))
    (prod omitted right : Register I) : Builder I (Register I × Register I × Register I) :=
  if zero then scanZero p rows xs prod omitted right else do
    let (l,r) ← scanOne p rows xs prod right
    pure (l,omitted,r)

def scanIndices {n : Nat} (start : Nat) : List (Fin n) → Prop
  | [] => True
  | i::rest => i.val = start ∧ scanIndices (start+1) rest

private theorem advanceScanState {I : Type} {s : SAT3} {number : I → Nat} {inputs base index rest tag : Nat}
    {old : Table I} {prod omitted right : Register I} {q : Store 18}
    (h : ScanStore s number inputs base index (rest+1) tag old prod omitted right q) :
    ScanStore s number inputs base (index+1) rest tag old prod omitted right (advanceScheduleStore q) := by
  obtain ⟨a,b,c,d⟩ := advanceSchedule_ordinals q index rest h.indexWord h.pos h.neg h.fuel
  refine ⟨?_,?_,?_,a,b,c,?_,?_,?_,?_,?_,d,?_,?_,?_,?_⟩
  all_goals first
    | exact (advanceSchedule_other q _ (by decide) (by decide) (by decide) (by decide)).trans h.rows
    | exact (advanceSchedule_other q _ (by decide) (by decide) (by decide) (by decide)).trans h.bits
    | exact (advanceSchedule_other q _ (by decide) (by decide) (by decide) (by decide)).trans h.pin
    | exact (advanceSchedule_other q _ (by decide) (by decide) (by decide) (by decide)).trans h.next
    | exact (advanceSchedule_other q _ (by decide) (by decide) (by decide) (by decide)).trans h.wire
    | exact (advanceSchedule_other q _ (by decide) (by decide) (by decide) (by decide)).trans h.prodReg
    | exact (advanceSchedule_other q _ (by decide) (by decide) (by decide) (by decide)).trans h.omittedReg
    | exact (advanceSchedule_other q _ (by decide) (by decide) (by decide) (by decide)).trans h.rightReg
    | exact (advanceSchedule_other q _ (by decide) (by decide) (by decide) (by decide)).trans h.trueBit
    | exact (advanceSchedule_other q _ (by decide) (by decide) (by decide) (by decide)).trans h.falseBit
    | exact (advanceSchedule_other q _ (by decide) (by decide) (by decide) (by decide)).trans h.tagOn
    | exact (advanceSchedule_other q _ (by decide) (by decide) (by decide) (by decide)).trans h.scratch

def scannedStep {I : Type} {n k : Nat} (zero : Bool) (p : Pins I n k)
    (rows : Fin (2^k) → Finset (Fin n × Bool)) (i : Fin n)
    (prod omitted right : Register I) : Builder I (Register I × Register I × Register I) :=
  if zero then zeroVariable p rows i prod omitted right else do
    let (l,r) ← oneVariable p rows i prod right
    pure (l,omitted,r)

theorem scanned_cons {I : Type} {n k : Nat} (zero : Bool) (p : Pins I n k)
    (rows : Fin (2^k) → Finset (Fin n × Bool)) (i : Fin n) (rest : List (Fin n))
    (prod omitted right : Register I) (old : Table I) :
    (scanned zero p rows (i::rest) prod omitted right).run old =
      let step := (scannedStep zero p rows i prod omitted right).run old
      (scanned zero p rows rest step.1.1 step.1.2.1 step.1.2.2).run step.2 := by
  cases zero <;> rfl

theorem scannedStep_appends {I : Type} {n k : Nat} (zero : Bool) (p : Pins I n k)
    (rows : Fin (2^k) → Finset (Fin n × Bool)) (i : Fin n)
    (a b c : Register I) : AppendsGates (scannedStep zero p rows i a b c) := by
  cases zero
  · exact appends_bind (appends_bind (appends_emit _) (fun _ =>
      appends_bind (appends_emit _) (fun _ =>
        appends_bind (appends_failure p rows i) (fun _ =>
          appends_bind (appends_emit _) (fun _ => appends_pure _))))) (fun _ => appends_pure _)
  · exact appends_bind (appends_emit _) (fun _ =>
      appends_bind (appends_emit _) (fun _ =>
        appends_bind (appends_emit _) (fun _ =>
          appends_bind (appends_emit _) (fun _ =>
            appends_bind (appends_failure p rows i) (fun _ =>
              appends_bind (appends_emit _) (fun _ => appends_pure _))))))

theorem scanned_appends {I : Type} {n k : Nat} (zero : Bool) (p : Pins I n k)
    (rows : Fin (2^k) → Finset (Fin n × Bool)) (xs : List (Fin n))
    (a b c : Register I) : AppendsGates (scanned zero p rows xs a b c) := by
  induction xs generalizing a b c with
  | nil =>
    cases zero <;> exact appends_pure _
  | cons i xs ih =>
    intro old
    let step := (scannedStep zero p rows i a b c).run old
    obtain ⟨u,hu⟩ := scannedStep_appends zero p rows i a b c old
    obtain ⟨v,hv⟩ := ih step.1.1 step.1.2.1 step.1.2.2 step.2
    refine ⟨u++v,?_⟩
    rw [scanned_cons]
    change ((scanned zero p rows xs step.1.1 step.1.2.1 step.1.2.2).run step.2).2 = _
    rw [hv,show step.2 = old++u from hu,List.append_assoc]

private theorem advanceScanState_bounded {I : Type} {s : SAT3} {number : I → Nat}
    {inputs base index rest tag : Nat} {old : Table I} {prod omitted right : Register I}
    {q : Store 18} {M : Nat}
    (h : ScanStore s number inputs base index (rest+1) tag old prod omitted right q)
    (fit : boundedStore q M) (cap : 2*(index+1)+1 ≤ M) :
    boundedStore (advanceScheduleStore q) M := by
  have next := advanceScanState h
  have fuel := fit 15
  rw [h.fuel,marks_len] at fuel
  intro j
  by_cases e₃ : j = 3
  · subst j
    rw [next.indexWord,marks_len]
    omega
  by_cases e₄ : j = 4
  · subst j
    rw [next.pos,marks_len]
    omega
  by_cases e₅ : j = 5
  · subst j
    rw [next.neg,marks_len]
    exact cap
  by_cases e₁₅ : j = 15
  · subst j
    rw [next.fuel,marks_len]
    omega
  rw [advanceSchedule_other _ _ e₃ e₄ e₅ e₁₅]
  exact fit j

set_option maxHeartbeats 1000000 in
theorem scheduleScan_runs {I : Type} (s : SAT3)
    (h : 0 < (normalized (CanonicalTrace.source s)).length) (zero : Bool)
    (p : Pins I (CanonicalTrace.source s).n (addressWidth (CanonicalTrace.source s)))
    (number : I → Nat) (inputs base : Nat)
    (pinOrder : consecutivePins number p.address (List.finRange (addressWidth (CanonicalTrace.source s))) base)
    (selector : ∀ i, number (p.selector i true) = 2*i.val ∧ number (p.selector i false) = 2*i.val+1)
    (xs : List (Fin (CanonicalTrace.source s).n)) (index tag : Nat) (ordered : scanIndices index xs)
    (old : Table I) (prod omitted right : Register I) (q : Store 18) (M : Nat)
    (state : ScanStore s number inputs base index xs.length tag old prod omitted right q)
    (fit : boundedStore q M) (ordBound : 2*(index+xs.length)+1 ≤ M) :
    let w := (Emitter.cachedRows (CanonicalTrace.source s) h).get
    let done := (scanned zero p w xs prod omitted right).run old
    let T := scanEnvelope s.word.length base (addressWidth (CanonicalTrace.source s))
      (paddedRankedSourceRows s).length zero xs.length M
    TableFits number inputs M done.2 →
    ∃ t ≤ T, ∃ z,
      (scheduleScan zero).Run (scheduleFrame q) t (scheduleFrame z) ∧
      ScanStore s number inputs base (index+xs.length) 0 tag done.2 done.1.1 done.1.2.1 done.1.2.2 z ∧
      boundedStore z M := by
  dsimp only
  intro finalCap
  induction xs generalizing index old prod omitted right q M with
  | nil =>
    have run : (scheduleScan zero).Run (scheduleFrame q) 1 (scheduleFrame q) :=
      Block.loop_done (scheduleCursor_empty q state.fuel)
    refine ⟨1,by simp [scanEnvelope],q,run,?_,fit⟩
    cases zero <;> exact state
  | cons i xs ih =>
    obtain ⟨idx,more⟩ := ordered
    let k := addressWidth (CanonicalTrace.source s)
    let rows := (paddedRankedSourceRows s).length
    let w := (Emitter.cachedRows (CanonicalTrace.source s) h).get
    let done := (scannedStep zero p w i prod omitted right).run old
    let D := variableBudget zero s.word.length base k rows M
    have ctx : ScheduleContext s number inputs base i old q :=
      ⟨state.rows,state.bits,state.pin,by rw [idx]; exact state.indexWord,
        state.next,state.wire,state.trueBit,state.falseBit,state.scratch⟩
    have pos : q 4 = marks (number (p.selector i true)) := by rw [(selector i).1,idx]; exact state.pos
    have neg : q 5 = marks (number (p.selector i false)) := by rw [(selector i).2,idx]; exact state.neg
    have headCap : TableFits number inputs M done.2 := by
      rw [scanned_cons] at finalCap
      exact TableFits.before (p := scanned zero p w xs done.1.1 done.1.2.1 done.1.2.2)
        finalCap (scanned_appends zero p w xs _ _ _)
    have step : ∃ u ≤ D, ∃ z,
        (variableBlock zero).Run (scheduleFrame q) u (scheduleFrame z) ∧
        ScanStore s number inputs base index (xs.length+1) tag done.2 done.1.1 done.1.2.1 done.1.2.2 z ∧
        boundedStore z M := by
      cases zero with
      | false =>
        obtain ⟨u,hu,z,R,c,l,r,a,b,f,cap,tagKeep,keep⟩ := scheduleOneVariable_runs s h i p number inputs base pinOrder
          old q M ctx pos neg prod state.prodReg right state.rightReg fit headCap
        exact ⟨u,hu,z,R,⟨c.rows,c.bits,c.pin,by rw [← idx]; exact c.index,
          a.trans state.pos,b.trans state.neg,c.next,c.wire,l,keep.trans state.omittedReg,r,
          f.trans state.fuel,c.trueBit,c.falseBit,tagKeep.trans state.tagOn,c.scratch⟩,cap⟩
      | true =>
        obtain ⟨u,hu,z,R,c,l,o,r,a,b,f,cap,tagKeep⟩ := scheduleZeroVariable_runs s h i p number inputs base pinOrder
          old q M ctx pos neg prod state.prodReg omitted state.omittedReg right state.rightReg fit headCap
        exact ⟨u,hu,z,R,⟨c.rows,c.bits,c.pin,by rw [← idx]; exact c.index,
          a.trans state.pos,b.trans state.neg,c.next,c.wire,l,o,r,f.trans state.fuel,
          c.trueBit,c.falseBit,tagKeep.trans state.tagOn,c.scratch⟩,cap⟩
    obtain ⟨u,hu,z,R,c,cap⟩ := step
    let next := advanceScheduleStore z
    have advance := scheduleAdvance_runs z
    have same : index+1+xs.length = index+(i::xs).length := by simp only [List.length_cons]; omega
    have currBound : 2*(index+1)+1 ≤ M := by
      simp only [List.length_cons] at ordBound
      omega
    have cap' : boundedStore next M := advanceScanState_bounded c cap currBound
    have suffix : TableFits number inputs M ((scanned zero p w xs done.1.1 done.1.2.1 done.1.2.2).run done.2).2 := by
      rw [scanned_cons] at finalCap
      exact finalCap
    obtain ⟨v,hv,endStore,tail,doneState,bound⟩ :=
      ih (index+1) more done.2 done.1.1 done.1.2.1 done.1.2.2 next M (advanceScanState c) cap'
        (by rw [same]; exact ordBound) suffix
    have go := scheduleCursor_live q xs.length state.fuel
    have run := Block.loop_step go (Block.seq_run R advance) tail
    rw [same] at doneState
    rw [scanned_cons]
    refine ⟨u+4+v+1,?_,endStore,run,doneState,bound⟩
    rw [show (i::xs).length = xs.length+1 by simp]
    change _ ≤ (D+5)*(xs.length+1)+1
    change v ≤ (D+5)*xs.length+1 at hv
    rw [Nat.mul_succ]
    omega

#print axioms scheduleScan_runs

end WidthPaper.ReductionComplete.Normalize
