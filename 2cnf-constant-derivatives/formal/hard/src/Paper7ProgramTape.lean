import Paper7StackMachine
import SequentialConverse
import VerifierClock
import Paper7.ReductionVerifierModel
import Mathlib.Data.List.OfFn

namespace WidthPaper.VII

open OrdinaryStack
open Paper7.WordSimulation.MultiTape (Config run code)

def inputWord (w : Paper7.ReductionLanguages.Input) : Word := List.ofFn w.2

theorem inputWord_pair (x : Paper7.ReductionLanguages.Input) {n : Nat} (w : Fin n → Bool) :
    inputWord (Paper7.ReductionLanguages.pair x w) = pairWord (inputWord x) (List.ofFn w) := by
  change List.ofFn (Fin.append (Fin.snoc (fun _ : Fin x.1 => true) false)
    (Fin.append x.2 w)) = _
  rw [List.ofFn_fin_append,List.ofFn_fin_append,List.ofFn_succ_last]
  simp [pairWord,inputWord,List.ofFn_const,List.append_assoc]

def outputTape (M : WidthPaper.Machine) : OrdinaryStack.Tapes M := ⟨1,by omega⟩

/-- On a represented halted configuration, two physical tape cells
distinguish the one-bit acceptance word from every other output. -/
def acceptsOutput {M : WidthPaper.Machine} (c : Config (Control M) (M.work+2) 2) : Bool :=
  let j := outputTape M
  let z := c.head j
  c.tape j z 0 && c.tape j z 1 && !c.tape j (z+1) 1

theorem acceptsOutput_iff {M : WidthPaper.Machine} {f : Frame M}
    {c : Config (Control M) (M.work+2) 2} (h : Represents M f c) :
    acceptsOutput c = true ↔ f.stack (outputTape M) = [true] := by
  have h₀ := h.2 (outputTape M) 0 0
  have h₁ := h.2 (outputTape M) 0 1
  have h₂ := h.2 (outputTape M) 1 1
  rw [Int.add_zero] at h₀ h₁
  dsimp only [acceptsOutput]
  rw [h₀,h₁,h₂]
  generalize f.stack (outputTape M) = w
  cases w with
  | nil => decide
  | cons b rest =>
    cases b <;> cases rest <;> simp [bitTrack,tapeSymbol,stackOffset]

theorem program_tape_run {p : Program} {w out : Word} {t : Nat}
    (h : p.Runs w t out) :
    let M := p.flatten
    let c := run (compile M) (startConfig M w) (2*(t-p.switches-1))
    (compile M).table[code (Paper7.WordSimulation.MultiTape.read c)] = none ∧
      (acceptsOutput c = true ↔ out = [true]) := by
  obtain ⟨u,ht,hu⟩ := h.flatten_execution
  have he : t-p.switches-1 = u-1 := by omega
  rw [he]
  obtain ⟨stop,hrep,hhalt,hout⟩ := runs_to_halt hu _ (startConfig_represents _ _)
  exact ⟨hhalt,(acceptsOutput_iff hrep).trans (by rw [show stop.stack (outputTape _) = out from hout])⟩

/-- Interpret an externally specified observation time in the ordinary
machine. This characterizes the exact bounded acceptance predicate,
including when the raw stack machine never halts. -/
theorem machine_accepts_by {M : WidthPaper.Machine} (w : Word) (k : Nat) :
    let c := run (compile M) (startConfig M w) (2*k)
    (∃ t ≤ k+1, M.Runs (M.initial w) t [true]) ↔
      (compile M).table[code (Paper7.WordSimulation.MultiTape.read c)] = none ∧
      acceptsOutput c = true := by
  dsimp only
  constructor
  · rintro ⟨t,ht,h⟩
    obtain ⟨stop,hrep,hhalt,hout⟩ := runs_to_halt h _ (startConfig_represents M w)
    have hsmall : 2*(t-1) ≤ 2*k := by omega
    let earlier := run (compile M) (startConfig M w) (2*(t-1))
    have hfixed (i : Nat) : run (compile M) earlier i = earlier := by
      induction i with
      | zero => rfl
      | succ i ih =>
        change Paper7.WordSimulation.MultiTape.step (compile M) (run (compile M) earlier i) = earlier
        rw [ih]
        exact Paper7.WordSimulation.MultiTape.halted (compile M) earlier hhalt
    have he : run (compile M) (startConfig M w) (2*k) = earlier := by
      conv_lhs => rw [← Nat.add_sub_of_le hsmall,Paper7.ReductionLanguages.run_add]
      exact hfixed _
    rw [he]
    exact ⟨hhalt,(acceptsOutput_iff hrep).mpr hout⟩
  · rintro ⟨hhalt,hacc⟩
    obtain ⟨t,ht,stop,hrep,hr⟩ := halt_to_runs (startConfig_represents M w) k hhalt
    have he := (acceptsOutput_iff hrep).mp hacc
    exact ⟨t,ht,by rwa [← he]⟩

def tapeAcceptAt (p : Program) (w : Word) (bound : Nat) : Prop :=
  p.switches+1 ≤ bound ∧
    let M := p.flatten
    let final := run (compile M) (startConfig M w) (2*(bound-p.switches-1))
    (compile M).table[code (Paper7.WordSimulation.MultiTape.read final)] = none ∧
      acceptsOutput final = true

theorem tapeAcceptAt_iff (p : Program) (w : Word) (bound : Nat) :
    tapeAcceptAt p w bound ↔ ∃ t ≤ bound, p.Runs w t [true] := by
  constructor
  · rintro ⟨hB,h⟩
    obtain ⟨t,hsmall,hr⟩ := (machine_accepts_by w (bound-p.switches-1)).mpr h
    exact ⟨t+p.switches,by omega,Program.flatten_reverse hr⟩
  · rintro ⟨t,hB,h⟩
    obtain ⟨u,hu,hr⟩ := h.flatten_execution
    have hp : 0 < u := by
      cases hr
      all_goals omega
    refine ⟨by omega,(machine_accepts_by w (bound-p.switches-1)).mp ?_⟩
    exact ⟨u,by omega,hr⟩

theorem verifyAt_tape (p : Program) (C d : Nat) (x witness : Word) :
    verifyAt p C d x witness = true ↔
      tapeAcceptAt p (pairWord x witness) (C*((pairWord x witness).length+2)^d) :=
  (verifyAt_iff p C d x witness).trans (tapeAcceptAt_iff p _ _).symm

end WidthPaper.VII

#print axioms WidthPaper.VII.acceptsOutput_iff
#print axioms WidthPaper.VII.program_tape_run
#print axioms WidthPaper.VII.machine_accepts_by
#print axioms WidthPaper.VII.verifyAt_tape
#print axioms WidthPaper.VII.inputWord_pair

