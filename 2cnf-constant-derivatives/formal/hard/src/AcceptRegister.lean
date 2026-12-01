import Paper7ProgramTape
import Paper7.ReductionVerifierModel
import Paper7.WordMultiTapeComposition

namespace WidthPaper.FinalHard

set_option autoImplicit false

open Paper7.WordSimulation
open Paper7.WordSimulation.MultiTape (Action Config Query code decodeKey decode_code applyAction result displacement)
open WidthPaper.VII OrdinaryStack

/-- Two transient phases recognise the original one-bit output. A dedicated
persistent control bit supplies the exact Paper VII acceptance register. -/
private def flagIndex {r : Nat} (i : Fin 4) : Fin (4+r) :=
  ⟨i.val,by have := i.isLt; omega⟩

private def mainIndex {r : Nat} (i : Fin r) : Fin (4+r) :=
  ⟨4+i.val,by have := i.isLt; omega⟩

private def flags {r : Nat} (phase : Fin 3) (answer : Bool) (bits : Fin r → Bool) :
    Fin (4+r) → Bool := fun i =>
  if hi : i.val < 3 then decide (⟨i.val,hi⟩ = phase)
  else if hi : i.val = 3 then answer else bits ⟨i.val-4,by have := i.isLt; omega⟩

@[simp] private theorem flags_main {r : Nat} (p : Fin 3) (a : Bool) (b : Fin r → Bool)
    (j : Fin r) : flags p a b (mainIndex j) = b j := by
  have h₁ : ¬ 4+j.val < 3 := by omega
  have h₂ : 4+j.val ≠ 3 := by omega
  simp [flags,mainIndex,h₁,h₂]

abbrev registerCount (M : Machine) := 4+OrdinaryStack.Control M
abbrev tapeCount (M : Machine) := M.work+2

private def sourceQuery (M : Machine) (v : Query (registerCount M) (tapeCount M) 2 → Bool) :
    Query (OrdinaryStack.Control M) (tapeCount M) 2 → Bool :=
  Sum.elim (fun i => v (.inl (mainIndex i))) (fun ij => v (.inr ij))

private def wrapAction (M : Machine) (a : Action (OrdinaryStack.Control M) (tapeCount M) 2) :
    Action (registerCount M) (tapeCount M) 2 :=
  ⟨flags 0 false a.register,a.write,a.move⟩

private def inspect (M : Machine) (v : Query (registerCount M) (tapeCount M) 2 → Bool)
    (phase : Fin 3) (candidate move : Bool) :
    Action (registerCount M) (tapeCount M) 2 :=
  ⟨flags phase candidate (v ∘ (Sum.inl ∘ mainIndex)),
    fun i j => v (.inr (i,j)),fun i => if move && decide (i = outputTape M) then 2 else 1⟩

private noncomputable def sourceAction (M : Machine) (v : Query (OrdinaryStack.Control M) (tapeCount M) 2 → Bool) :
    Option (Action (OrdinaryStack.Control M) (tapeCount M) 2) :=
  (compile M).table[code v]

private noncomputable def augmentedAction (M : Machine) (v : Query (registerCount M) (tapeCount M) 2 → Bool) :
    Option (Action (registerCount M) (tapeCount M) 2) :=
  if v (.inl (flagIndex 0)) then
    match sourceAction M (sourceQuery M v) with
    | some a => some (wrapAction M a)
    | none => some (inspect M v 1 (v (.inr (outputTape M,0)) && v (.inr (outputTape M,1))) true)
  else if v (.inl (flagIndex 1)) then
    some (inspect M v 2 (v (.inl (flagIndex 3)) && !v (.inr (outputTape M,1))) false)
  else none

noncomputable def registerMachine (M : Machine) :
    MultiTape.Machine (registerCount M) (tapeCount M) 2 :=
  ⟨Vector.ofFn (fun i => augmentedAction M (decodeKey i))⟩

noncomputable def decider (M : Machine) : Paper7.ReductionLanguages.Decider where
  q := registerCount M
  k := tapeCount M
  machine := registerMachine M
  control := flags 0 false (encodeControl M false M.start (fun _ => none))
  accept := flagIndex 3

private def embed (M : Machine) (c : Config (OrdinaryStack.Control M) (tapeCount M) 2)
    (p : Fin 3) (a : Bool) : Config (registerCount M) (tapeCount M) 2 :=
  ⟨flags p a c.register,c.head,c.tape⟩

private theorem read_source (M : Machine) (c : Config (OrdinaryStack.Control M) (tapeCount M) 2)
    (p : Fin 3) (a : Bool) :
    sourceQuery M (MultiTape.read (embed M c p a)) = MultiTape.read c := by
  funext i
  cases i
  · simp [sourceQuery,embed,MultiTape.read]
  · rfl

private theorem fetched (M : Machine) (c : Config (registerCount M) (tapeCount M) 2) :
    (registerMachine M).table[code (MultiTape.read c)] = augmentedAction M (MultiTape.read c) := by
  change (Vector.ofFn _)[(code (MultiTape.read c)).val] = _
  rw [Vector.getElem_ofFn]
  change augmentedAction M (decodeKey (code (MultiTape.read c))) = _
  rw [decode_code]

private theorem flag_read (M : Machine) (c : Config (OrdinaryStack.Control M) (tapeCount M) 2)
    (phase : Fin 3) (a : Bool) (i : Fin 3) :
    MultiTape.read (embed M c phase a) (.inl (flagIndex ⟨i.val,by have := i.isLt; omega⟩)) =
      decide (i = phase) := by
  change flags phase a c.register _ = _
  simp [flags,flagIndex,i.isLt]

private theorem initial_embed (M : Machine) (x : Paper7.ReductionLanguages.Input) :
    (decider M).initial x = embed M (startConfig M (inputWord x)) 0 false := by
  apply Paper7.ReductionLanguages.config_ext
  · rfl
  · rfl
  · funext j z b
    have hbit : b.val = 0 ↔ b = 0 := by
      constructor
      · intro he
        exact Fin.ext (show b.val = (0 : Fin 2).val from he)
      · intro he
        rw [he]
        rfl
    by_cases hj : j.val = 0
    all_goals by_cases hz : z < 0
    all_goals by_cases hi : z.toNat < x.1
    all_goals by_cases hp : b = 0
    all_goals
      have hnonneg : ¬ z < 0 → 0 ≤ z := le_of_not_gt
      simp [Paper7.ReductionLanguages.Decider.initial,Paper7.ReductionLanguages.Decider.inputStart,
        MultiTape.initial,MultiTape.initialCell,MultiTape.seedValue,decider,embed,startConfig,
        Machine.initial,stackOffset,inputWord,bitTrack,tapeSymbol,hj,hz,hi,
        hnonneg,not_le_of_gt,hbit,hp,-Fin.val_eq_zero_iff]


private theorem original_flag (M : Machine) (c : Config (OrdinaryStack.Control M) (tapeCount M) 2)
    (p : Fin 3) (b : Bool) :
    (MultiTape.read (embed M c p b) ∘ (Sum.inl ∘ mainIndex)) = c.register := by
  funext i
  exact flags_main _ _ _ _

private theorem read_tape (M : Machine) (c : Config (OrdinaryStack.Control M) (tapeCount M) 2)
    (p : Fin 3) (a : Bool) (j : Fin (tapeCount M)) (b : Fin 2) :
    MultiTape.read (embed M c p a) (.inr (j,b)) = c.tape j (c.head j) b := rfl

private theorem apply_wrap (M : Machine) (c : Config (OrdinaryStack.Control M) (tapeCount M) 2)
    (a : Action (OrdinaryStack.Control M) (tapeCount M) 2) :
    applyAction (wrapAction M a) (embed M c 0 false) = embed M (applyAction a c) 0 false := rfl

private theorem active_step (M : Machine) (c : Config (OrdinaryStack.Control M) (tapeCount M) 2)
    (h : (compile M).table[code (MultiTape.read c)] ≠ none) :
    MultiTape.step (decider M).machine (embed M c 0 false) =
      embed M (MultiTape.step (compile M) c) 0 false := by
  have hflag : MultiTape.read (embed M c 0 false) (.inl (flagIndex 0)) = true :=
    flag_read M c 0 false 0
  change MultiTape.step (registerMachine M) (embed M c 0 false) =
    embed M (MultiTape.step (compile M) c) 0 false
  unfold MultiTape.step result
  rw [fetched]
  unfold augmentedAction
  rw [if_pos hflag,read_source]
  unfold sourceAction
  cases he : (compile M).table[code (MultiTape.read c)] with
  | none => contradiction
  | some a => exact apply_wrap M c a

private theorem run_active (M : Machine) (c : Config (OrdinaryStack.Control M) (tapeCount M) 2)
    (t : Nat) (h : ∀ j < t, (compile M).table[code (MultiTape.read
      (MultiTape.run (compile M) c j))] ≠ none) :
    MultiTape.run (decider M).machine (embed M c 0 false) t =
      embed M (MultiTape.run (compile M) c t) 0 false := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [MultiTape.run,ih (fun j hj => h j (by omega)),active_step M _ (h t (by omega))]
    rfl

private def advanceOutput (M : Machine) (c : Config (OrdinaryStack.Control M) (tapeCount M) 2) :
    Config (OrdinaryStack.Control M) (tapeCount M) 2 :=
  {c with head := fun j => if j=outputTape M then c.head j+1 else c.head j}

private theorem inspect_step (M : Machine) (c : Config (OrdinaryStack.Control M) (tapeCount M) 2)
    (p q : Fin 3) (a b move : Bool) :
    applyAction (inspect M (MultiTape.read (embed M c p a)) q b move) (embed M c p a) =
      embed M (if move then advanceOutput M c else c) q b := by
  apply Paper7.ReductionLanguages.config_ext
  · change flags q b (MultiTape.read (embed M c p a) ∘ (Sum.inl ∘ mainIndex)) = _
    rw [original_flag]
    cases move <;> rfl
  · funext j
    change c.head j + displacement (if move && decide (j = outputTape M) then 2 else 1) =
      (if move then advanceOutput M c else c).head j
    cases move <;> by_cases h : j=outputTape M <;> simp [advanceOutput,displacement,h]
  · funext j z bit
    change (if z=c.head j then MultiTape.read (embed M c p a) (.inr (j,bit))
      else c.tape j z bit) = (if move then advanceOutput M c else c).tape j z bit
    rw [read_tape]
    cases move <;> by_cases h : z=c.head j <;> simp [h,advanceOutput]

private theorem final_probe (M : Machine) (c : Config (OrdinaryStack.Control M) (tapeCount M) 2)
    (stop : (compile M).table[code (MultiTape.read c)] = none) :
    MultiTape.run (decider M).machine (embed M c 0 false) 2 =
      embed M (advanceOutput M c) 2 (acceptsOutput c) := by
  let j := outputTape M
  let candidate := c.tape j (c.head j) 0 && c.tape j (c.head j) 1
  have h0 : MultiTape.step (decider M).machine (embed M c 0 false) =
      embed M (advanceOutput M c) 1 candidate := by
    have hf : MultiTape.read (embed M c 0 false) (.inl (flagIndex 0)) = true :=
      flag_read M c 0 false 0
    change MultiTape.step (registerMachine M) (embed M c 0 false) = _
    unfold MultiTape.step result
    rw [fetched]
    unfold augmentedAction
    rw [if_pos hf,read_source]
    unfold sourceAction
    rw [stop]
    change applyAction (inspect M (MultiTape.read (embed M c 0 false)) 1 candidate true)
      (embed M c 0 false) = _
    exact inspect_step M c 0 1 false candidate true
  have h1 : MultiTape.step (decider M).machine (embed M (advanceOutput M c) 1 candidate) =
      embed M (advanceOutput M c) 2 (acceptsOutput c) := by
    let c' := advanceOutput M c
    have hf0 : MultiTape.read (embed M c' 1 candidate) (.inl (flagIndex 0)) = false :=
      flag_read M c' 1 candidate 0
    have hf1 : MultiTape.read (embed M c' 1 candidate) (.inl (flagIndex 1)) = true :=
      flag_read M c' 1 candidate 1
    have hflag : MultiTape.read (embed M c' 1 candidate) (.inl (flagIndex 3)) = candidate := by
      change flags 1 candidate c'.register (flagIndex 3) = candidate
      rfl
    have ht : MultiTape.read (embed M c' 1 candidate) (.inr (j,1)) = c.tape j (c.head j+1) 1 := by
      rw [read_tape]
      simp [c',advanceOutput,j]
    change MultiTape.step (registerMachine M) (embed M c' 1 candidate) = _
    unfold MultiTape.step result
    rw [fetched]
    unfold augmentedAction
    rw [hf0,if_neg Bool.false_ne_true,if_pos hf1,hflag,ht]
    exact inspect_step M c' 1 2 candidate (acceptsOutput c) false
  change MultiTape.step (decider M).machine (MultiTape.step (decider M).machine (embed M c 0 false)) = _
  rw [h0,h1]

/-- The ordinary machine performs two tape steps for each original update,
then reads two adjacent output cells and sets its designated accept bit. -/
theorem decider_run {M : Machine} (x : Paper7.ReductionLanguages.Input) {t : Nat} {b : Bool}
    (h : M.Runs (M.initial (inputWord x)) t [b]) :
    ∃ time ≤ 2*t, let final := MultiTape.run (decider M).machine ((decider M).initial x) time
      (decider M).stopped final ∧ final.register (decider M).accept = b := by
  let start := startConfig M (inputWord x)
  obtain ⟨f,hrep,hstop,hout⟩ := runs_to_halt h start (startConfig_represents M _)
  obtain ⟨u,hu,hactive,huf,heq⟩ :=
    Paper7.WordSimulation.MultiTape.Sequential.earliest (compile M) start (2*(t-1)) hstop
  have hb : acceptsOutput (MultiTape.run (compile M) start u) = b := by
    rw [heq]
    cases b
    · apply Bool.eq_false_of_not_eq_true
      intro hc
      have hh := (acceptsOutput_iff hrep).mp hc
      rw [show f.stack (outputTape M) = [false] from hout] at hh
      contradiction
    · exact (acceptsOutput_iff hrep).mpr hout
  have ht : 0 < t := by cases h; all_goals omega
  refine ⟨u+2,by omega,?_⟩
  dsimp only
  rw [initial_embed,Paper7.ReductionLanguages.run_add,run_active M start u hactive,final_probe M _ huf,hb]
  constructor
  · unfold Paper7.ReductionLanguages.Decider.stopped
    change (registerMachine M).table[code (MultiTape.read
      (embed M (advanceOutput M (MultiTape.run (compile M) start u)) 2 b))] = none
    rw [fetched]
    unfold augmentedAction
    have h0 : MultiTape.read (embed M (advanceOutput M (MultiTape.run (compile M) start u)) 2 b)
        (.inl (flagIndex 0)) = false :=
      flag_read M (advanceOutput M (MultiTape.run (compile M) start u)) 2 b 0
    have h1 : MultiTape.read (embed M (advanceOutput M (MultiTape.run (compile M) start u)) 2 b)
        (.inl (flagIndex 1)) = false :=
      flag_read M (advanceOutput M (MultiTape.run (compile M) start u)) 2 b 1
    rw [h0,h1]
    rfl
  · rfl


end WidthPaper.FinalHard

#print axioms WidthPaper.FinalHard.decider_run

