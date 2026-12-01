import TapeZipper
import Paper7.WordMultiTapeMachine
import Mathlib.Logic.Equiv.Fin.Basic

namespace WidthPaper.VII.OrdinaryStack

open Paper7.WordSimulation.MultiTape
  (Action Config Query code decodeKey decode_code read applyAction result displacement)

abbrev Tapes (M : WidthPaper.Machine) := Fin (M.work + 2)
abbrev Control (M : WidthPaper.Machine) := 1 + (M.states + (M.work+2)*2)

def ctrlIndex (M : WidthPaper.Machine) :
    Unit ⊕ (Fin M.states ⊕ (Tapes M × Fin 2)) ≃ Fin (Control M) :=
  (finOneEquiv.symm.sumCongr ((Equiv.refl _).sumCongr finProdFinEquiv |>.trans finSumFinEquiv)).trans
    finSumFinEquiv

def bitTrack (p : TapeSymbol) (j : Fin 2) : Bool := if j = 0 then p.1 else p.2

def encodeControl (M : WidthPaper.Machine) (pushPhase : Bool) (q : Fin M.states)
    (pushes : Tapes M → Option Bool) : Fin (Control M) → Bool :=
  (fun
    | .inl _ => pushPhase
    | .inr (.inl i) => decide (i = q)
    | .inr (.inr (j,b)) => bitTrack (tapeSymbol (pushes j)) b) ∘ (ctrlIndex M).symm

def isPushPhase (M : WidthPaper.Machine) (regs : Fin (Control M) → Bool) : Bool :=
  regs (ctrlIndex M (.inl ()))

noncomputable def decodedState (M : WidthPaper.Machine) (regs : Fin (Control M) → Bool) :
    Fin M.states := by
  classical
  exact if h : ∃ s, regs (ctrlIndex M (.inr (.inl s))) = true then Classical.choose h else M.start

def pending (M : WidthPaper.Machine) (regs : Fin (Control M) → Bool) (j : Tapes M) : Option Bool :=
  readSymbol (regs (ctrlIndex M (.inr (.inr (j,0)))),
    regs (ctrlIndex M (.inr (.inr (j,1)))))

theorem phase_roundtrip (M : WidthPaper.Machine) (b : Bool) (q : Fin M.states)
    (ps : Tapes M → Option Bool) :
    isPushPhase M (encodeControl M b q ps) = b := by
  simp [isPushPhase,encodeControl]

theorem state_roundtrip (M : WidthPaper.Machine) (b : Bool) (q : Fin M.states)
    (ps : Tapes M → Option Bool) :
    decodedState M (encodeControl M b q ps) = q := by
  classical
  have hp : ∃ s, encodeControl M b q ps (ctrlIndex M (.inr (.inl s))) = true := by
    exact ⟨q,by simp [encodeControl]⟩
  rw [decodedState,dif_pos hp]
  have hc := Classical.choose_spec hp
  simpa only [encodeControl,Function.comp_apply,Equiv.symm_apply_apply,decide_eq_true_eq] using hc

theorem pending_roundtrip (M : WidthPaper.Machine) (b : Bool) (q : Fin M.states)
    (ps : Tapes M → Option Bool) (j : Tapes M) :
    pending M (encodeControl M b q ps) j = ps j := by
  have h : (bitTrack (tapeSymbol (ps j)) 0,bitTrack (tapeSymbol (ps j)) 1) =
      tapeSymbol (ps j) := by simp [bitTrack]
  simpa [pending,encodeControl] using congrArg readSymbol h |>.trans (readSymbol_tapeSymbol (ps j))

def topBits (M : WidthPaper.Machine) (v : Query (Control M) (M.work+2) 2 → Bool)
    (i : Tapes M) : TapeSymbol := (v (.inr (i,0)),v (.inr (i,1)))

def queued (op : StackOp) : Option Bool := match op with
  | .push b => some b
  | _ => none

/-- Left movement reserves the new top cell. The second move phase
writes there. Pops clear the old top and leave an empty tape stationary. -/
def firstAction (M : WidthPaper.Machine) (v : Query (Control M) (M.work+2) 2 → Bool)
    (q : Fin M.states) (ops : Tapes M → StackOp) :
    Action (Control M) (M.work+2) 2 :=
  ⟨encodeControl M true q (queued ∘ ops),
    fun i bit => match ops i with
      | .pop => false
      | _ => v (.inr (i,bit)),
    fun i => match ops i with
      | .push _ => 0
      | .pop => if (readSymbol (topBits M v i)).isSome then 2 else 1
      | .keep => 1⟩

def pushAction (M : WidthPaper.Machine) (v : Query (Control M) (M.work+2) 2 → Bool)
    (q : Fin M.states) (ps : Tapes M → Option Bool) :
    Action (Control M) (M.work+2) 2 :=
  ⟨encodeControl M false q (fun _ => none),fun i bit =>
      match ps i with
      | none => v (.inr (i,bit))
      | some b => bitTrack (tapeSymbol (some b)) bit,
    fun _ => 1⟩

noncomputable def transition (M : WidthPaper.Machine)
    (v : Query (Control M) (M.work+2) 2 → Bool) : Option (Action (Control M) (M.work+2) 2) :=
  let regs := v ∘ Sum.inl
  let q := decodedState M regs
  if isPushPhase M regs then some (pushAction M v q (pending M regs))
  else (M.action q (fun i => readSymbol (topBits M v i))).map (fun (p,ops) => firstAction M v p ops)

noncomputable def compile (M : WidthPaper.Machine) :
    Paper7.WordSimulation.MultiTape.Machine (Control M) (M.work+2) 2 :=
  ⟨Vector.ofFn (fun i => transition M (decodeKey i))⟩

theorem compiled_lookup (M : WidthPaper.Machine)
    (v : Query (Control M) (M.work+2) 2 → Bool) :
    (compile M).table[code v] = transition M v := by
  simp [compile,decode_code]

def Represents (M : WidthPaper.Machine) (f : Frame M)
    (c : Config (Control M) (M.work+2) 2) : Prop :=
  c.register = encodeControl M false f.state (fun _ => none) ∧
  ∀ j offset bit,
    c.tape j (c.head j + offset) bit = bitTrack (tapeSymbol (stackOffset (f.stack j) offset)) bit

theorem Represents.read_top {M : WidthPaper.Machine} {f : Frame M}
    {c : Config (Control M) (M.work+2) 2} (h : Represents M f c) (i : Tapes M) :
    readSymbol (topBits M (read c) i) = (f.stack i).head? := by
  have h₀ := h.2 i 0 0
  have h₁ := h.2 i 0 1
  simp only [Int.add_zero] at h₀ h₁
  have hbits : topBits M (read c) i = tapeSymbol (stackOffset (f.stack i) 0) := by
    apply Prod.ext
    · simpa [topBits,Paper7.WordSimulation.MultiTape.read,bitTrack] using h₀
    · simpa [topBits,Paper7.WordSimulation.MultiTape.read,bitTrack] using h₁
  rw [hbits,readSymbol_tapeSymbol]
  simp [stackOffset,List.head?_eq_getElem?]

theorem Represents.first_transition {M : WidthPaper.Machine} {f : Frame M}
    {c : Config (Control M) (M.work+2) 2} (h : Represents M f c) :
    (compile M).table[code (read c)] =
      (M.action f.state (fun i => (f.stack i).head?)).map
        (fun (p,ops) => firstAction M (read c) p ops) := by
  rw [compiled_lookup]
  have hc : (read c ∘ Sum.inl) = encodeControl M false f.state (fun _ => none) := h.1
  simp [transition,hc,state_roundtrip,phase_roundtrip,h.read_top]

theorem second_transition (M : WidthPaper.Machine)
    (c : Config (Control M) (M.work+2) 2) (q : Fin M.states)
    (ps : Tapes M → Option Bool) (hc : c.register = encodeControl M true q ps) :
    (compile M).table[code (read c)] = some (pushAction M (read c) q ps) := by
  rw [compiled_lookup]
  have hr : (read c ∘ Sum.inl) = encodeControl M true q ps := hc
  have hp : pending M (encodeControl M true q ps) = ps :=
    funext (pending_roundtrip M true q ps)
  simp [transition,hr,state_roundtrip,phase_roundtrip,hp]

private theorem read_at {M : WidthPaper.Machine} (c : Config (Control M) (M.work+2) 2)
    (j : Tapes M) (bit : Fin 2) : read c (.inr (j,bit)) = c.tape j (c.head j) bit :=
  rfl

private theorem displacement_zero : displacement (0 : Fin 3) = -1 := rfl
private theorem displacement_one : displacement (1 : Fin 3) = 0 := rfl
private theorem displacement_two : displacement (2 : Fin 3) = 1 := rfl

private theorem passCurrent {q k B : Nat} (c : Config q k B) (j : Fin k) (z : Int) (b : Fin B) :
    (if z = c.head j then c.tape j (c.head j) b else c.tape j z b) = c.tape j z b := by
  by_cases h : z = c.head j
  · simp [h]
  · exact if_neg h

def commit (M : WidthPaper.Machine) (c : Config (Control M) (M.work+2) 2)
    (q : Fin M.states) (ops : Tapes M → StackOp) : Config (Control M) (M.work+2) 2 :=
  let first := applyAction (firstAction M (read c) q ops) c
  applyAction (pushAction M (read first) q (queued ∘ ops)) first

private theorem noHeadMove {q k B : Nat} (a : Action q k B) (c : Config q k B)
    (j : Fin k) (h : a.move j = 1) : (applyAction a c).head j = c.head j := by
  change c.head j + displacement (a.move j) = c.head j
  simp [h,displacement]

/-- Each committed pair of ordinary tape steps moves the represented
stacks by exactly one transition, including pops on empty stacks. -/
theorem Represents.commit {M : WidthPaper.Machine} {f : Frame M}
    {c : Config (Control M) (M.work+2) 2} (h : Represents M f c)
    (q : Fin M.states) (ops : Tapes M → StackOp) :
    Represents M ⟨q,fun j => (ops j).apply (f.stack j)⟩ (OrdinaryStack.commit M c q ops) := by
  refine ⟨rfl,fun j offset bit => ?_⟩
  let first := applyAction (firstAction M (read c) q ops) c
  let second := pushAction M (read first) q (queued ∘ ops)
  change (applyAction second first).tape j ((applyAction second first).head j + offset) bit =
    bitTrack (tapeSymbol (stackOffset ((ops j).apply (f.stack j)) offset)) bit
  rw [noHeadMove second first j rfl]
  change (if first.head j+offset = first.head j then second.write j bit
    else first.tape j (first.head j+offset) bit) = _
  have hfirst (z : Int) : first.tape j z bit =
      if z=c.head j then
        (match ops j with
          | .pop => false
          | _ => c.tape j (c.head j) bit)
      else c.tape j z bit := rfl
  have hhead : first.head j = c.head j + displacement
      (match ops j with
       | .push _ => 0
       | .pop => if (f.stack j).head?.isSome then 2 else 1
       | .keep => 1) := by
    change c.head j + displacement ((firstAction M (read c) q ops).move j) = _
    simp only [firstAction,h.read_top]
  cases ho : ops j with
  | keep =>
    have he : second.write j bit = first.tape j (first.head j) bit := by
      simp [second,pushAction,ho,queued,read_at]
    rw [he,passCurrent,hfirst,hhead]
    simp only [ho,displacement_one,Int.add_zero,StackOp.apply]
    rw [passCurrent]
    exact h.2 j offset bit
  | push b =>
    have he : second.write j bit = bitTrack (tapeSymbol (some b)) bit := by
      simp [second,pushAction,ho,queued]
    rw [he,hhead]
    simp only [ho,displacement_zero,StackOp.apply]
    have hc : c.head j + (-1) + offset = c.head j + (offset-1) := by omega
    have hz : c.head j + (offset-1) = c.head j + (-1) ↔ offset = 0 := by omega
    rw [hc]
    simp only [hz,hfirst,ho,passCurrent]
    rw [h.2 j (offset-1) bit]
    rcases lt_trichotomy offset 0 with hneg | rfl | hpos
    · have hbefore : ¬ 0 ≤ offset-1 := by omega
      simp only [if_neg (ne_of_lt hneg),stackOffset,if_neg hbefore,if_neg (not_le_of_gt hneg)]
    · rfl
    · have hn : offset.toNat = (offset-1).toNat+1 := by omega
      have hbefore : 0 ≤ offset-1 := by omega
      simp only [if_neg (ne_of_gt hpos),stackOffset,if_pos hpos.le,if_pos hbefore]
      rw [hn,List.getElem?_cons_succ]
  | pop =>
    have he : second.write j bit = first.tape j (first.head j) bit := by
      simp [second,pushAction,ho,queued,read_at]
    rw [he,passCurrent,hfirst,hhead]
    cases hw : f.stack j with
    | nil =>
      have hz : c.head j + offset = c.head j ↔ offset = 0 := by omega
      simp only [ho,List.head?_nil,Option.isSome_none,reduceCtorEq,if_false,displacement_one,
        Int.add_zero,hz,StackOp.apply,List.tail_nil]
      by_cases hzero : offset = 0
      · subst offset
        simp [bitTrack,tapeSymbol,stackOffset]
      · rw [if_neg hzero]
        simpa [hw] using h.2 j offset bit
    | cons b rest =>
      have hz : c.head j + 1 + offset = c.head j ↔ offset = -1 := by omega
      simp only [ho,List.head?_cons,Option.isSome_some,if_true,displacement_two,
        StackOp.apply,List.tail_cons,hz]
      by_cases hzero : offset = -1
      · subst offset
        simp [bitTrack,tapeSymbol,stackOffset]
      · rw [if_neg hzero]
        have ha : c.head j + 1 + offset = c.head j+(offset+1) := by omega
        rw [ha,h.2 j (offset+1) bit,hw]
        by_cases hpos : 0 ≤ offset
        · have hn : (offset+1).toNat = offset.toNat+1 := by omega
          simp [stackOffset,hpos,show 0 ≤ offset+1 by omega,hn]
        · simp [stackOffset,hpos,show ¬ 0 ≤ offset+1 by omega]

open Paper7.WordSimulation.MultiTape (step run halted) in
theorem Represents.step_pair {M : WidthPaper.Machine} {f : Frame M}
    {c : Config (Control M) (M.work+2) 2} (h : Represents M f c)
    {q : Fin M.states} {ops : Tapes M → StackOp}
    (ht : M.action f.state (fun i => (f.stack i).head?) = some (q,ops)) :
    Represents M ⟨q,fun j => (ops j).apply (f.stack j)⟩ (step (compile M) (step (compile M) c)) := by
  have first : step (compile M) c = applyAction (firstAction M (read c) q ops) c := by
    unfold step result
    rw [h.first_transition,ht]
    rfl
  rw [first]
  let c₁ := applyAction (firstAction M (read c) q ops) c
  have second : step (compile M) c₁ = applyAction (pushAction M (read c₁) q (queued ∘ ops)) c₁ := by
    unfold step result
    rw [second_transition M c₁ q (queued ∘ ops) rfl]
    rfl
  change Represents M _ (step (compile M) c₁)
  rw [second]
  exact h.commit q ops

def startConfig (M : WidthPaper.Machine) (w : Word) : Config (Control M) (M.work+2) 2 :=
  let f := M.initial w
  ⟨encodeControl M false f.state (fun _ => none), fun _ => 0,
    fun j z b => bitTrack (tapeSymbol (stackOffset (f.stack j) z)) b⟩

theorem startConfig_represents (M : WidthPaper.Machine) (w : Word) :
    Represents M (M.initial w) (startConfig M w) := by
  exact ⟨rfl,fun j offset b => by simp [startConfig]⟩

open Paper7.WordSimulation.MultiTape (step run) in
private theorem run_from_step {Q K B : Nat}
    (m : Paper7.WordSimulation.MultiTape.Machine Q K B) (c : Config Q K B) (t : Nat) :
    run m (step m c) t = run m c (t+1) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    change step m (run m (step m c) t) = step m (run m c (t+1))
    rw [ih]

open Paper7.WordSimulation.MultiTape (step run) in
/-- A halting stack run reaches a stopped configuration on the fixed
two-track ordinary machine. The stack halt is charged in its model. -/
theorem runs_to_halt {M : WidthPaper.Machine} {f : Frame M} {t : Nat} {out : Word}
    (hr : M.Runs f t out) (c : Config (Control M) (M.work+2) 2) (hc : Represents M f c) :
    ∃ stop, let final := run (compile M) c (2*(t-1))
      Represents M stop final ∧ (compile M).table[code (read final)] = none ∧
        stop.stack ⟨1, by omega⟩ = out := by
  induction hr generalizing c with
  | halt h =>
    refine ⟨_,hc,?_,rfl⟩
    change (compile M).table[code (read c)] = none
    rw [hc.first_transition,h]
    rfl
  | @next frame q ops steps output ha later ih =>
    let c₂ := step (compile M) (step (compile M) c)
    obtain ⟨stop,hfinal,hhalt,hout⟩ := ih c₂ (hc.step_pair ha)
    have hs : 0 < steps := by cases later <;> omega
    have ht : 2*(steps + 1 - 1) = 2*(steps-1)+1+1 := by omega
    refine ⟨stop,?_⟩
    dsimp only
    rw [ht, ← run_from_step, ← run_from_step]
    exact ⟨hfinal,hhalt,hout⟩

open Paper7.WordSimulation.MultiTape (step run halted) in
theorem halt_to_runs {M : WidthPaper.Machine} {f : Frame M}
    {c : Config (Control M) (M.work+2) 2} (hc : Represents M f c) (k : Nat)
    (hh : (compile M).table[code (read (run (compile M) c (2*k)))] = none) :
    ∃ t ≤ k+1, ∃ stop, Represents M stop (run (compile M) c (2*k)) ∧
      M.Runs f t (stop.stack ⟨1, by omega⟩) := by
  induction k generalizing c f with
  | zero =>
    have h : M.action f.state (fun i => (f.stack i).head?) = none := by
      change (compile M).table[code (read c)] = none at hh
      rw [hc.first_transition] at hh
      cases ha : M.action f.state (fun i => (f.stack i).head?) with
      | none => rfl
      | some a => simp [ha] at hh
    exact ⟨1,by omega,f,hc,.halt h⟩
  | succ k ih =>
    cases ha : M.action f.state (fun i => (f.stack i).head?) with
    | none =>
      have hstop : (compile M).table[code (read c)] = none := by
        rw [hc.first_transition,ha]
        rfl
      have fixed (i : Nat) : run (compile M) c i = c := by
        induction i with
        | zero => rfl
        | succ i hi =>
          change step (compile M) (run (compile M) c i) = c
          rw [hi]
          exact halted (compile M) c hstop
      exact ⟨1,by omega,f,by rwa [fixed],.halt ha⟩
    | some a =>
      obtain ⟨q,ops⟩ := a
      let c₂ := step (compile M) (step (compile M) c)
      have he : run (compile M) c₂ (2*k) = run (compile M) c (2*(k+1)) := by
        dsimp only [c₂]
        rw [run_from_step,run_from_step]
        congr 1
      have hhalt : (compile M).table[code (read (run (compile M) c₂ (2*k)))] = none :=
        he.symm ▸ hh
      obtain ⟨t,ht,stop,hrep,hr⟩ := ih (hc.step_pair ha) hhalt
      exact ⟨t+1,by omega,stop,he ▸ hrep,.next ha hr⟩

end WidthPaper.VII.OrdinaryStack

#print axioms WidthPaper.VII.OrdinaryStack.Represents.first_transition
#print axioms WidthPaper.VII.OrdinaryStack.second_transition
#print axioms WidthPaper.VII.OrdinaryStack.Represents.step_pair
#print axioms WidthPaper.VII.OrdinaryStack.runs_to_halt
#print axioms WidthPaper.VII.OrdinaryStack.halt_to_runs
