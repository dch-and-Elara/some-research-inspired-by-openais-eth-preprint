import AddressRankReader
import DenseSortedLoop

set_option autoImplicit false

namespace WidthPaper.ReductionComplete.Normalize

open ReadTwo FinalHard.Blocks

def taggedRows (ws : List Word) : Word := ws.flatMap StackLookup.field

private def rowCountState (w acc : Word) : Store 12 := fun j =>
  if j = 0 then w else if j = 1 then acc else []

private def eatRow : Block 12 :=
  (readTagAt 0 2 7 (by decide) (by decide) (by decide)).seq
    ((clear 7).seq (changeOne 1 (.push true)))

def countAddressRows : Block 12 := Block.loop (nonempty 0) eatRow

private theorem eatRow_runs (w tail acc : Word) :
    eatRow.Run (rowCountState (StackLookup.field w++tail) acc) (5*w.length+5)
      (rowCountState tail (true::acc)) := by
  let s := rowCountState (StackLookup.field w++tail) acc
  let m := rowCountState tail acc
  let q := put m 7 w.reverse
  have read := readTagAt_runs 0 2 7 (by decide) (by decide) (by decide) s w tail rfl
  have eq : put (put s 0 tail) 7 (w.reverse++s 7) = q := by
    rw [show s 7 = [] from rfl,List.append_nil]
    funext j
    fin_cases j <;> rfl
  rw [eq] at read
  have clean := clear_run 7 q
  have same : put q 7 [] = m := by
    change put (put m 7 w.reverse) 7 [] = m
    rw [put_again,← show m 7 = [] from rfl,put_same]
  rw [show q 7 = w.reverse from put_here ..,List.length_reverse,same] at clean
  have write := changeOne_run (k:=12) 1 (.push true) m
  have final : put m 1 (StackOp.apply (.push true) (m 1)) = rowCountState tail (true::acc) := by
    funext j
    fin_cases j <;> rfl
  rw [final] at write
  have joined := Block.seq_run read (Block.seq_run clean write)
  have t : 2*w.length+2+(3*w.length+1+2) = 5*w.length+5 := by omega
  rwa [t] at joined

theorem countAddressRows_runs (ws : List Word) (acc : Word) :
    ∃ t ≤ 6*(taggedRows ws).length+1,
      countAddressRows.Run (rowCountState (taggedRows ws) acc) t
        (rowCountState [] (marks ws.length++acc)) := by
  induction ws generalizing acc with
  | nil => exact ⟨1,by simp [taggedRows],Block.loop_done rfl⟩
  | cons w ws ih =>
    obtain ⟨u,hu,later⟩ := ih (true::acc)
    have first := eatRow_runs w (taggedRows ws) acc
    have live : nonempty 0 (tops (rowCountState (StackLookup.field w++taggedRows ws) acc)) = true := by
      cases w <;> rfl
    have run := Block.loop_step live first later
    have exactOut : marks ws.length++true::acc = marks (w::ws).length++acc := by
      rw [show true::acc = marks 1++acc from rfl,← List.append_assoc,marks_concat]
      rfl
    rw [exactOut] at run
    refine ⟨5*w.length+5+u+1,?_,run⟩
    rw [show taggedRows (w::ws) = StackLookup.field w++taggedRows ws from rfl,List.length_append,field_length]
    omega

def addressCountProgram : Program := .primitive countAddressRows.machine

theorem addressCountProgram_runs (ws : List Word) :
    ∃ t ≤ 6*(taggedRows ws).length+1,
      addressCountProgram.Runs (taggedRows ws) t (marks ws.length) := by
  obtain ⟨t,ht,h⟩ := countAddressRows_runs ws []
  have initial : countAddressRows.machine.initial (taggedRows ws) =
      ⟨countAddressRows.entry,rowCountState (taggedRows ws) []⟩ := by
    unfold Machine.initial
    apply congrArg (fun st : Store 12 => (⟨countAddressRows.entry,st⟩ : Frame countAddressRows.machine))
    funext j
    fin_cases j <;> rfl
  refine ⟨t,ht,.primitive ?_⟩
  rw [initial]
  simpa only [rowCountState,if_false,if_true,List.append_nil] using h.physical

#print axioms countAddressRows_runs
#print axioms addressCountProgram_runs

end WidthPaper.ReductionComplete.Normalize

