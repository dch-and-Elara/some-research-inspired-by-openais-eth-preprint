import ScheduleStep

set_option autoImplicit false

namespace WidthPaper.ReductionComplete.Normalize

open ReadTwo CNFCompiler CNFTrace FinalHard.Blocks StackWire

def scheduleFailureFactor : Block 60 :=
  (scheduleExclusion true 8).seq
    ((scheduleGate .conj 4 8 9).seq
      ((scheduleExclusion false 8).seq
        ((scheduleGate .conj 5 8 8).seq
          ((scheduleGate .xor 9 8 8).seq (clear (scheduleBank 9))))))

def failureStore {I : Type} (number : I → Nat) (inputs : Nat) (q : Store 18)
    (result : Register I × Table I) : Store 18 :=
  put (saveStep number inputs q 8 result) 9 []

def failureFactorBudget (L base k rows M : Nat) : Nat :=
  let ex := fun U => excludeCallCost L base k rows U U
  let G := scheduleGateBudget
  let A := ex M
  let B := G (M+A)
  let C := ex (M+A+B)
  let D := G (M+A+B+C)
  let E := G (M+A+B+C+D)
  A+B+C+D+E+(3*(M+A+B+C+D+E)+1)

private theorem excludeBudget_mono (L base k rows M : Nat) {u v : Nat} (h : u ≤ v) :
    excludeCallCost L base k rows u M ≤ excludeCallCost L base k rows v M := by
  unfold excludeCallCost
  apply scheduleCallTime_mono _ _ le_rfl
  unfold oneExclusionCost
  dsimp only
  gcongr

private theorem scheduleExclusion_current {I : Type} (s : SAT3)
    (h : 0 < (CNFTrace.normalized (CanonicalTrace.source s)).length)
    (i : Fin (CanonicalTrace.source s).n) (sign : Bool)
    (p : Pins I (CanonicalTrace.source s).n (addressWidth (CanonicalTrace.source s)))
    (number : I → Nat) (inputs base : Nat)
    (pinOrder : consecutivePins number p.address (List.finRange (addressWidth (CanonicalTrace.source s))) base)
    (old : Table I) (q : Store 18) (M : Nat)
    (context : ScheduleContext s number inputs base i old q) (fit : boundedStore q M) :
    let k := addressWidth (CanonicalTrace.source s)
    let rows := (paddedRankedSourceRows s).length
    let done := (excludes p (Emitter.cachedRows (CanonicalTrace.source s) h).get i sign).run old
    ∃ t ≤ excludeCallCost s.word.length base k rows M M,
      (scheduleExclusion sign 8).Run (scheduleFrame q) t
        (scheduleFrame (saveStep number inputs q 8 done)) := by
  dsimp only
  obtain ⟨t,ht,run⟩ := scheduleExclusion_runs s h i sign p number inputs base pinOrder old q M 8
    (by decide) context fit
  have fresh := fit 6
  rw [context.next,marks_len] at fresh
  exact ⟨t,ht.trans (excludeBudget_mono _ _ _ _ _ fresh),run⟩

theorem scheduleFailureFactor_runs {I : Type} (s : SAT3)
    (h : 0 < (CNFTrace.normalized (CanonicalTrace.source s)).length)
    (i : Fin (CanonicalTrace.source s).n)
    (p : Pins I (CanonicalTrace.source s).n (addressWidth (CanonicalTrace.source s)))
    (number : I → Nat) (inputs base : Nat)
    (pinOrder : consecutivePins number p.address (List.finRange (addressWidth (CanonicalTrace.source s))) base)
    (old : Table I) (q : Store 18) (M : Nat)
    (context : ScheduleContext s number inputs base i old q)
    (pos : q 4 = marks (number (p.selector i true)))
    (neg : q 5 = marks (number (p.selector i false)))
    (fit : boundedStore q M) :
    let k := addressWidth (CanonicalTrace.source s)
    let rows := (paddedRankedSourceRows s).length
    let done := (failureFactor p (Emitter.cachedRows (CanonicalTrace.source s) h).get i).run old
    ∃ t ≤ failureFactorBudget s.word.length base k rows M,
      scheduleFailureFactor.Run (scheduleFrame q) t
        (scheduleFrame (failureStore number inputs q done)) := by
  dsimp only
  let w := (Emitter.cachedRows (CanonicalTrace.source s) h).get
  let k := addressWidth (CanonicalTrace.source s)
  let rows := (paddedRankedSourceRows s).length
  let E := fun U => excludeCallCost s.word.length base k rows U U
  let G := scheduleGateBudget
  let U₁ := M+E M
  let U₂ := U₁+G U₁
  let U₃ := U₂+E U₂
  let U₄ := U₃+G U₃
  let U₅ := U₄+G U₄
  let a := (excludes p w i true).run old
  let ga := (emit (binaryGate false (.inl (p.selector i true)) a.1)).run a.2
  let b := (excludes p w i false).run ga.2
  let gb := (emit (binaryGate false (.inl (p.selector i false)) b.1)).run b.2
  let both := (emit (binaryGate true ga.1 gb.1)).run gb.2
  let q₁ := saveStep number inputs q 8 a
  let q₂ := saveStep number inputs q₁ 9 ga
  let q₃ := saveStep number inputs q₂ 8 b
  let q₄ := saveStep number inputs q₃ 8 gb
  let q₅ := saveStep number inputs q₄ 8 both
  obtain ⟨t₁,ht₁,R₁⟩ := scheduleExclusion_current s h i true p number inputs base pinOrder old q M context fit
  have c₁ : ScheduleContext s number inputs base i a.2 q₁ := context.step 8 (by decide) (by decide) a
  have b₁ : boundedStore q₁ U₁ := scheduleFrame_grow fit R₁ ht₁
  have p₁ : q₁ 4 = marks (number (p.selector i true)) :=
    (saveStep_other number inputs q 8 4 a (by decide) (by decide) (by decide)).trans pos
  obtain ⟨t₂,ht₂,R₂⟩ := scheduleBinaryCurrent_runs c₁ U₁ false 4 8 9 (by decide) (by decide)
    (by decide) (.inl (p.selector i true)) a.1 p₁ (saveStep_at number inputs q 8 a) b₁
  have c₂ : ScheduleContext s number inputs base i ga.2 q₂ := c₁.step 9 (by decide) (by decide) ga
  have b₂ : boundedStore q₂ U₂ := scheduleFrame_grow b₁ R₂ ht₂
  obtain ⟨t₃,ht₃,R₃⟩ := scheduleExclusion_current s h i false p number inputs base pinOrder ga.2 q₂ U₂ c₂ b₂
  have c₃ : ScheduleContext s number inputs base i b.2 q₃ := c₂.step 8 (by decide) (by decide) b
  have b₃ : boundedStore q₃ U₃ := scheduleFrame_grow b₂ R₃ ht₃
  have m₃ : q₃ 5 = marks (number (p.selector i false)) :=
    (saveStep_other number inputs q₂ 8 5 b (by decide) (by decide) (by decide)).trans
      ((saveStep_other number inputs q₁ 9 5 ga (by decide) (by decide) (by decide)).trans
        ((saveStep_other number inputs q 8 5 a (by decide) (by decide) (by decide)).trans neg))
  obtain ⟨t₄,ht₄,R₄⟩ := scheduleBinaryCurrent_runs c₃ U₃ false 5 8 8 (by decide) (by decide)
    (by decide) (.inl (p.selector i false)) b.1 m₃ (saveStep_at number inputs q₂ 8 b) b₃
  have c₄ : ScheduleContext s number inputs base i gb.2 q₄ := c₃.step 8 (by decide) (by decide) gb
  have b₄ : boundedStore q₄ U₄ := scheduleFrame_grow b₃ R₄ ht₄
  have p₄ : q₄ 9 = marks (Emitter.registerNumber number inputs ga.1) :=
    (saveStep_other number inputs q₃ 8 9 gb (by decide) (by decide) (by decide)).trans
      ((saveStep_other number inputs q₂ 8 9 b (by decide) (by decide) (by decide)).trans
        (saveStep_at number inputs q₁ 9 ga))
  obtain ⟨t₅,ht₅,R₅⟩ := scheduleBinaryCurrent_runs c₄ U₄ true 9 8 8 (by decide) (by decide)
    (by decide) ga.1 gb.1 p₄ (saveStep_at number inputs q₃ 8 gb) b₄
  have b₅ : boundedStore q₅ U₅ := scheduleFrame_grow b₄ R₅ ht₅
  have R₆ := clear_run (scheduleBank 9) (scheduleFrame q₅)
  have time₆ : (scheduleFrame q₅ (scheduleBank 9)).length ≤ U₅ :=
    (congrArg List.length (twoStores_left q₅ (fun _ : Bank 40 => []) 9)).symm ▸ b₅ 9
  have putEq : put (scheduleFrame q₅) (scheduleBank 9) [] = scheduleFrame (put q₅ 9 []) :=
    twoStores_put_first q₅ (fun _ : Bank 40 => []) 9 []
  rw [putEq] at R₆
  have result :
      put q₅ 9 [] = failureStore number inputs q ((failureFactor p w i).run old) := by
    change put q₅ 9 [] = failureStore number inputs q both
    funext j
    fin_cases j <;> rfl
  rw [result] at R₆
  refine ⟨_,?_,Block.seq_run R₁ (Block.seq_run R₂ (Block.seq_run R₃ (Block.seq_run R₄
    (Block.seq_run R₅ R₆))))⟩
  change t₁ ≤ E M at ht₁
  change t₂ ≤ G U₁ at ht₂
  change t₃ ≤ E U₂ at ht₃
  change t₄ ≤ G U₃ at ht₄
  change t₅ ≤ G U₄ at ht₅
  change _ ≤ E M+G U₁+E U₂+G U₃+G U₄+(3*U₅+1)
  dsimp only [U₅,U₄,U₃,U₂,U₁] at ht₁ ht₂ ht₃ ht₄ ht₅ time₆ ⊢
  omega

#print axioms scheduleFailureFactor_runs

end WidthPaper.ReductionComplete.Normalize
