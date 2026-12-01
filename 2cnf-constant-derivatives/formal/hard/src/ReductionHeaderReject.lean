import ReductionHeaderWords
import ChoiceWriter

set_option autoImplicit false

namespace WidthPaper.ReductionComplete.FrameLoad

open FinalHard.Blocks Emitter SignedWord

private theorem stack_length {k : Nat} {B : Block k} {q : Fin B.states}
    {s out : Store k} {t : Nat} (h : B.Exec q s t out) (i : Bank k) :
    (out i).length ≤ (s i).length + t := by
  induction h with
  | done h => omega
  | @step q q' s op t out act rest ih =>
    have fit : ((op i).apply (s i)).length ≤ (s i).length+1 := by
      cases op i with
      | keep => exact Nat.le_succ _
      | pop =>
        cases s i with
        | nil => decide
        | cons bit tail =>
          change tail.length ≤ tail.length+1+1
          omega
      | push bit => exact Nat.le_refl _
    change (out i).length ≤ ((op i).apply (s i)).length + t at ih
    omega

/-- A standalone header status program. The full emitter should instead
link its clause loop directly after loadHeaders to retain the loaded banks. -/
def headerStatusBlock : Block 5 :=
  loadHeaders.seq ((clear 1).seq (Block.atom fun v i =>
    if i = 1 then .push (v 4 == some true) else .keep))

def headerStatusProgram : Program := .primitive headerStatusBlock.machine

private theorem finish_status {base : Store 5} {w : Word} {s : Store 5} {t : Nat} {b : Bool}
    (h : loadHeaders.Run (registers base w [] [] []) t s) (bit : s 4 = [b])
    (emptyOut : base 1 = []) :
    ∃ u ≤ 4*t+3,
      headerStatusBlock.Run (registers base w [] [] []) u
        (put (put s 1 []) 1 [b]) := by
  have hout : (registers base w [] [] []) 1 = [] := emptyOut
  have hlen := stack_length h (1 : Bank 5)
  rw [hout] at hlen
  simp only [List.length_nil,Nat.zero_add] at hlen
  let op : Tops 5 → Ops 5 := fun v i =>
    if i = 1 then .push (v 4 == some true) else .keep
  have r := Block.atom_run op (put s 1 [])
  have e : update (op (tops (put s 1 []))) (put s 1 []) = put (put s 1 []) 1 [b] := by
    funext j
    have hv : (tops (put s 1 []) 4 == some true) = b := by
      rw [show (tops (put s 1 [])) 4 = some b by
        change (put s 1 [] 4).head? = some b
        rw [put_other _ (by decide : (4 : Bank 5) ≠ 1),bit]
        rfl]
      cases b <;> rfl
    by_cases hj : j = 1 <;> simp [update,op,hj,hv,StackOp.apply,put]
  rw [e] at r
  exact ⟨_,by omega,Block.seq_run h (Block.seq_run (clear_run 1 s) r)⟩

theorem headerStatus_runs (w : Word) :
    ∃ t ≤ 16*w.length+55, headerStatusProgram.Runs w t [(readHeaders w).isSome] := by
  let base : Store 5 := fun _ => []
  have ini : headerStatusBlock.machine.initial w =
      ⟨headerStatusBlock.entry,registers base w [] [] []⟩ := by
    unfold Machine.initial
    apply congrArg (fun st : Store 5 => (⟨headerStatusBlock.entry,st⟩ : Frame headerStatusBlock.machine))
    funext i
    fin_cases i <;> rfl
  have lift {s : Store 5} {t : Nat} {b : Bool} (h : loadHeaders.Run (registers base w [] [] []) t s)
      (bit : s 4 = [b]) (ht : t ≤ 4*w.length+13) :
      ∃ u ≤ 16*w.length+55, headerStatusProgram.Runs w u [b] := by
    obtain ⟨u,hu,hr⟩ := finish_status h bit rfl
    refine ⟨u,by omega,.primitive ?_⟩
    rw [ini]
    simpa only [put_here] using hr.physical
  cases eq : readHeaders w with
  | none =>
    obtain ⟨t,ht,s,hs,h⟩ := loadHeaders_bad base w eq
    exact lift hs h ht
  | some a =>
    obtain ⟨vs,cs,body⟩ := a
    obtain ⟨t,ht,hr⟩ := loadHeaders_ok base eq
    exact lift hr rfl ht

def malformedHeaderProgram (z signed : Bool) (g : Nat) : Program :=
  headerStatusProgram.then (.primitive (choiceWriter [] (fallbackInstance z signed g).word))

/-- Both target families get a genuine no-instance on the lexical
malformed-header branch. The fixed word depends only on the fixed
target, family, and girth threshold. -/
theorem malformedHeader_runs (w : Word) (h : readHeaders w = none)
    (z signed : Bool) (g : Nat) :
    let x := totalInstance w z signed g
    ¬ x.yes (if z then 0 else 1) ∧
      ∃ t ≤ 16*w.length+57+(fallbackInstance z signed g).word.length,
        (malformedHeaderProgram z signed g).Runs w t x.word := by
  obtain ⟨hex,hn⟩ := bad_headers_promised_no w h z signed g
  obtain ⟨t,ht,hr⟩ := headerStatus_runs w
  rw [h] at hr
  have wr := choiceWriter_runs_choose [] (fallbackInstance z signed g).word false
  refine ⟨hn,t+1+((fallbackInstance z signed g).word.length+1),by omega,?_⟩
  rw [hex]
  exact .then hr wr

#print axioms headerStatus_runs
#print axioms malformedHeader_runs

end WidthPaper.ReductionComplete.FrameLoad

