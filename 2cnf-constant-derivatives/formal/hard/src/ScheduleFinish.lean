import ScheduleLoop

set_option autoImplicit false

namespace WidthPaper.ReductionComplete.Normalize

open ReadTwo CNFCompiler CNFTrace FinalHard.Blocks StackWire

def finalOneBlock : Block 60 := scheduleGate .xor 10 12 8

private def pinAdvanceOp (_ : Tops 18) (j : Bank 18) : StackOp :=
  if j = 1 then .pop else if j = 2 then .push true else .keep

private def pinAdvance : Block 60 := liftBlock scheduleBank (Block.atom pinAdvanceOp)

private def pinAdvanceStore (q : Store 18) : Store 18 :=
  put (put q 1 (q 1).tail) 2 (true::q 2)

private theorem pinAdvance_runs (q : Store 18) :
    pinAdvance.Run (scheduleFrame q) 2 (scheduleFrame (pinAdvanceStore q)) := by
  have h := Block.atom_run pinAdvanceOp q
  have eq : update (pinAdvanceOp (tops q)) q = pinAdvanceStore q := by
    funext j
    fin_cases j <;> rfl
  rw [eq] at h
  exact lift_first_run (fun _ : Bank 40 => []) h

def scheduleAddressGuard : Block 60 :=
  Block.loop (nonempty (scheduleBank 1)) ((scheduleGate .conj 8 2 8).seq pinAdvance)

def finalZeroBlock : Block 60 :=
  (scheduleGate .conj 11 18 8).seq (scheduleAddressGuard.seq (scheduleGate .xor 8 12 8))

structure FinishFields {I : Type} (number : I → Nat) (inputs : Nat)
    (old : Table I) (q : Store 18) : Prop where
  next : q 6 = marks (inputs+old.length)
  wire : q 7 = scheduleWire number inputs old
  scratch : q 19 = []

theorem FinishFields.step {I : Type} {number : I → Nat} {inputs : Nat} {old : Table I}
    {q : Store 18} (h : FinishFields number inputs old q) (step : Register I × Table I) :
    FinishFields number inputs step.2 (saveStep number inputs q 8 step) := by
  constructor
  · rfl
  · rfl
  · exact (saveStep_other number inputs q 8 19 step (by decide) (by decide) (by decide)).trans h.scratch

theorem gateFinish_run {I : Type} {number : I → Nat} {inputs : Nat} {old : Table I}
    {q : Store 18} (ctx : FinishFields number inputs old q) (M : Nat)
    (xor : Bool) (a b : Bank 18) (ha : a ≠ 19) (hb : b ≠ 19)
    (l r : Register I) (lhs : q a = selectorRank l number inputs)
    (rhs : q b = selectorRank r number inputs) (fit : boundedStore q M) :
    let done := (emit (binaryGate xor l r)).run old
    ∃ t ≤ scheduleGateBudget M,
      (scheduleGate (binaryOpcode xor) a b 8 ha hb).Run (scheduleFrame q) t
        (scheduleFrame (saveStep number inputs q 8 done)) :=
  scheduleBinary_runs number inputs old q M xor a b 8 ha hb (by decide) l r lhs rhs
    ctx.next ctx.wire ctx.scratch fit

private theorem append_andAddress {I : Type} {k : Nat} (pin : Fin k → I)
    (ys : List (Fin k)) (r : Register I) : AppendsGates (andAddress pin ys r) := by
  induction ys generalizing r with
  | nil => exact appends_pure _
  | cons j ys ih =>
    exact appends_bind (appends_emit _) (fun r' => ih r')

private theorem pin_advance_other (q : Store 18) (j : Bank 18) (a : j ≠ 1) (b : j ≠ 2) :
    pinAdvanceStore q j = q j := by
  simp only [pinAdvanceStore,put_other _ a,put_other _ b]

private theorem schedule_guard_test (q : Store 18) (isEmpty : Bool) (h : (q 1).isEmpty = isEmpty) :
    nonempty (scheduleBank 1) (tops (scheduleFrame q)) = !isEmpty := by
  change (scheduleFrame q (scheduleBank 1)).head?.isSome = !isEmpty
  rw [show scheduleFrame q (scheduleBank 1) = q 1 from twoStores_left q _ 1,← h]
  cases q 1 <;> rfl

theorem scheduleAddressGuard_runs {I : Type} {k : Nat} (number : I → Nat) (inputs : Nat)
    (pin : Fin k → I) (ys : List (Fin k)) (base M : Nat)
    (pins : consecutivePins number pin ys base) (keep : base+ys.length ≤ M)
    (old : Table I) (r : Register I) (q : Store 18)
    (ctx : FinishFields number inputs old q) (a : q 8 = selectorRank r number inputs)
    (b : q 2 = marks base) (fuel : q 1 = List.replicate ys.length false) (fit : boundedStore q M) :
    let done := (andAddress pin ys r).run old
    TableFits number inputs M done.2 →
    ∃ t ≤ (scheduleGateBudget M+3)*ys.length+1, ∃ z,
      scheduleAddressGuard.Run (scheduleFrame q) t (scheduleFrame z) ∧
      FinishFields number inputs done.2 z ∧ z 8 = selectorRank done.1 number inputs ∧
      z 12 = q 12 ∧ boundedStore z M := by
  dsimp only
  intro cap
  induction ys generalizing base old r q with
  | nil =>
    have guard := schedule_guard_test q true (by rw [fuel]; rfl)
    exact ⟨1,by simp, q, Block.loop_done guard,ctx,a,rfl,fit⟩
  | cons j ys ih =>
    obtain ⟨jID,rest⟩ := pins
    let gate := Gate.and r (.inl (pin j))
    let step := (emit gate).run old
    let mid := saveStep number inputs q 8 step
    have cap' : TableFits number inputs M ((andAddress pin ys step.1).run step.2).2 := cap
    have head : TableFits number inputs M step.2 :=
      TableFits.before (p := andAddress pin ys step.1) cap' (append_andAddress pin ys step.1)
    have rhs : q 2 = selectorRank (.inl (pin j)) number inputs := by
      change q 2 = marks (number (pin j))
      rw [jID]
      exact b
    obtain ⟨u,hu,first⟩ := gateFinish_run ctx M false 8 2 (by decide) (by decide)
      r (.inl (pin j)) a rhs fit
    have midFit : boundedStore mid M := boundedEmitStep fit 8 gate old head
    have midCtx : FinishFields number inputs step.2 mid := ctx.step step
    let walk := pinAdvanceStore mid
    have run := pinAdvance_runs mid
    have walkCtx : FinishFields number inputs step.2 walk :=
      ⟨(pin_advance_other mid 6 (by decide) (by decide)).trans midCtx.next,
       (pin_advance_other mid 7 (by decide) (by decide)).trans midCtx.wire,
       (pin_advance_other mid 19 (by decide) (by decide)).trans midCtx.scratch⟩
    have fuel' : walk 1 = List.replicate ys.length false := by
      change (saveStep number inputs q 8 step 1).tail = _
      rw [saveStep_other number inputs q 8 1 step (by decide) (by decide) (by decide),
        fuel,List.length_cons,List.replicate_succ]
      rfl
    have b' : walk 2 = marks (base+1) := by
      change true::saveStep number inputs q 8 step 2 = _
      rw [saveStep_other number inputs q 8 2 step (by decide) (by decide) (by decide),b,marks_cons]
    have a' : walk 8 = selectorRank step.1 number inputs :=
      (pin_advance_other mid 8 (by decide) (by decide)).trans (saveStep_at number inputs q 8 step)
    have keep' : base+1+ys.length ≤ M := by simp only [List.length_cons] at keep; omega
    have walkFit : boundedStore walk M := by
      apply (midFit.put 1 _ _).put 2
      · rw [← show walk 2 = true::mid 2 from rfl,b',marks_len]
        omega
      · have f : (mid 1).length ≤ M := midFit 1
        rw [← List.drop_one,List.length_drop]
        omega
    obtain ⟨v,hv,z,last,c,selected,rightOK,zfit⟩ := ih (base+1) rest keep' step.2 step.1 walk
      walkCtx a' b' fuel' walkFit cap'
    have unchanged : walk 12 = q 12 :=
      (pin_advance_other mid 12 (by decide) (by decide)).trans
        (saveStep_other number inputs q 8 12 step (by decide) (by decide) (by decide))
    have go := schedule_guard_test q false (by rw [fuel,List.length_cons,List.replicate_succ]; rfl)
    have all := Block.loop_step go (Block.seq_run first run) last
    refine ⟨u+2+v+1,?_,z,all,c,selected,rightOK.trans unchanged,zfit⟩
    change _ ≤ (scheduleGateBudget M+3)*(ys.length+1)+1
    rw [Nat.mul_succ]
    omega

def finishZeroSpec {I : Type} {k : Nat} (tag : I) (pin : Fin k → I)
    (omitted right : Register I) : Builder I (Register I) := do
  let selected ← emit (.and omitted (.inl tag))
  let guarded ← andAddress pin (List.finRange k) selected
  emit (.xor guarded right)

theorem finishZero_appends {I : Type} {k : Nat} (tag : I) (pin : Fin k → I)
    (omitted right : Register I) : AppendsGates (finishZeroSpec tag pin omitted right) :=
  appends_bind (appends_emit _) (fun r =>
    appends_bind (append_andAddress pin _ r) (fun _ => appends_emit _))

theorem finalZero_runs {I : Type} {k : Nat} (number : I → Nat) (inputs base M : Nat)
    (tag : I) (pin : Fin k → I) (ordered : consecutivePins number pin (List.finRange k) base)
    (baseFit : base+k ≤ M) (old : Table I) (q : Store 18)
    (ctx : FinishFields number inputs old q)
    (omitted right : Register I) (a : q 11 = selectorRank omitted number inputs)
    (r : q 12 = selectorRank right number inputs) (tagOn : q 18 = selectorRank (.inl tag) number inputs)
    (b : q 2 = marks base) (fuel : q 1 = List.replicate k false) (fit : boundedStore q M) :
    let done := (finishZeroSpec tag pin omitted right).run old
    TableFits number inputs M done.2 →
    ∃ t ≤ (scheduleGateBudget M+3)*k+2*scheduleGateBudget M+1, ∃ z,
      finalZeroBlock.Run (scheduleFrame q) t (scheduleFrame z) ∧ FinishFields number inputs done.2 z ∧
      z 8 = selectorRank done.1 number inputs ∧ boundedStore z M := by
  dsimp only
  intro cap
  let gate := Gate.and omitted (.inl tag)
  let step := (emit gate).run old
  let guarded := (andAddress pin (List.finRange k) step.1).run step.2
  let mid := saveStep number inputs q 8 step
  have byGuard : TableFits number inputs M guarded.2 :=
    TableFits.before (p := emit (.xor guarded.1 right)) cap (appends_emit _)
  have head : TableFits number inputs M step.2 :=
    TableFits.before (p := andAddress pin (List.finRange k) step.1) byGuard (append_andAddress pin _ step.1)
  obtain ⟨u,hu,first⟩ := gateFinish_run ctx M false 11 18 (by decide) (by decide)
    omitted (.inl tag) a tagOn fit
  have midFit : boundedStore mid M := boundedEmitStep fit 8 gate old head
  have pinOn : mid 2 = marks base :=
    (saveStep_other number inputs q 8 2 step (by decide) (by decide) (by decide)).trans b
  have fuelOn : mid 1 = List.replicate (List.finRange k).length false := by
    rw [List.length_finRange]
    exact (saveStep_other number inputs q 8 1 step (by decide) (by decide) (by decide)).trans fuel
  obtain ⟨v,hv,z,body,guardCtx,reg,keep,guardFit⟩ :=
    scheduleAddressGuard_runs number inputs pin (List.finRange k) base M ordered (by simpa using baseFit)
      step.2 step.1 mid (ctx.step step) (saveStep_at number inputs q 8 step) pinOn fuelOn midFit byGuard
  have r' : z 12 = selectorRank right number inputs :=
    keep.trans ((saveStep_other number inputs q 8 12 step (by decide) (by decide) (by decide)).trans r)
  obtain ⟨w,hw,finish⟩ := gateFinish_run guardCtx M true 8 12 (by decide) (by decide) guarded.1 right reg r' guardFit
  let final := (emit (Gate.xor guarded.1 right)).run guarded.2
  have all := Block.seq_run first (Block.seq_run body finish)
  refine ⟨u+(v+w),?_,saveStep number inputs z 8 final,all,guardCtx.step final,
    saveStep_at number inputs z 8 final,boundedEmitStep guardFit 8 _ guarded.2 cap⟩
  rw [List.length_finRange] at hv
  omega

#print axioms scheduleAddressGuard_runs
#print axioms finalZero_runs

end WidthPaper.ReductionComplete.Normalize
