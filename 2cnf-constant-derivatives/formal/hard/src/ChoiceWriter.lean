import EasyReader

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace WidthPaper.SignedWord

private def selected (yes no : Word) (answer : Bool) : Word :=
  if answer then yes else no

private theorem selected_cap (yes no : Word) (answer : Bool) :
    (selected yes no answer).length ≤ max yes.length no.length := by
  cases answer
  · exact le_max_right _ _
  · exact le_max_left _ _

private def outputOps (bit : Bool) (i : Fin 2) : StackOp :=
  if i.val = 1 then .push bit else .keep

/-- One transition pushes one output bit. The single received answer
bit stays on the input stack throughout the writing phase. -/
def choiceWriter (yes no : Word) : Machine where
  work := 0
  states := max yes.length no.length+1
  start := ⟨0,Nat.zero_lt_succ _⟩
  action q top :=
    let answer := top 0 == some true
    let out := selected yes no answer
    if h : q.val < out.length then
      some (⟨q.val+1, Nat.succ_lt_succ (h.trans_le (selected_cap yes no answer))⟩,
        outputOps (out.reverse[q.val]'(by simpa using h)))
    else none

private def prefixFrame (yes no : Word) (answer : Bool) (written : Word)
    (h : written.length ≤ (selected yes no answer).length) :
    Frame (choiceWriter yes no) :=
  ⟨⟨written.length,Nat.lt_succ_of_le (h.trans (selected_cap yes no answer))⟩,
    fun i => if i.val=0 then [answer] else written.reverse⟩

private theorem writer_suffix (yes no : Word) (answer : Bool) (suffix written : Word)
    (h : written.length ≤ (selected yes no answer).length)
    (pieces : (selected yes no answer).reverse = written ++ suffix) :
    (choiceWriter yes no).Runs (prefixFrame yes no answer written h) (suffix.length+1)
      (selected yes no answer) := by
  have lengthEq : (selected yes no answer).length = written.length+suffix.length := by
    simpa only [List.length_reverse,List.length_append] using congrArg List.length pieces
  induction suffix generalizing written with
  | nil =>
    simp only [List.length_nil,Nat.add_zero] at lengthEq
    have endOfWord : ¬ written.length < (selected yes no answer).length := by omega
    have out : written.reverse = selected yes no answer := by
      simpa using (congrArg List.reverse pieces).symm
    rw [← out]
    apply Machine.Runs.halt
    cases answer <;> simp_all [choiceWriter,prefixFrame,selected]
  | cons bit tail ih =>
    simp only [List.length_cons] at lengthEq
    have room : written.length < (selected yes no answer).length := by omega
    have nextRoom : (written++[bit]).length ≤ (selected yes no answer).length := by
      simpa using (Nat.succ_le_of_lt room)
    have nextPieces : (selected yes no answer).reverse = (written++[bit])++tail := by
      simpa only [List.append_assoc,List.singleton_append] using pieces
    let R := choiceWriter yes no
    let nextState : Fin R.states := ⟨written.length+1,Nat.succ_lt_succ
      (room.trans_le (selected_cap yes no answer))⟩
    have getBit : (selected yes no answer).reverse[written.length]'(by simpa using room) = bit := by
      rw [getElem_congr_coll pieces]
      simp [List.getElem_append_right]
    have action : R.action (prefixFrame yes no answer written h).state
        (fun i => ((prefixFrame yes no answer written h).stack i).head?) =
          some (nextState,outputOps bit) := by
      have answerBit : (((prefixFrame yes no answer written h).stack 0).head? == some true) = answer := by
        cases answer <;> rfl
      change (if h' : written.length <
        (selected yes no (((prefixFrame yes no answer written h).stack 0).head? == some true)).length
        then _ else _) = _
      simp only [answerBit,dif_pos room]
      change some (nextState, outputOps ((selected yes no answer).reverse[written.length]'(by simpa using room))) = _
      rw [getBit]
    have frameEq : (⟨nextState,fun i => (outputOps bit i).apply
        ((prefixFrame yes no answer written h).stack i)⟩ : Frame R) =
          prefixFrame yes no answer (written++[bit]) nextRoom := by
      congr 1
      · apply Fin.ext
        simp [nextState]
      · funext i
        fin_cases i <;> simp [R,choiceWriter,prefixFrame,outputOps,StackOp.apply]
    have run := Machine.Runs.next action (frameEq.symm ▸
      (ih (written++[bit]) nextRoom nextPieces (by
        simp only [List.length_append,List.length_singleton]
        omega)))
    exact run

theorem choiceWriter_runs (yes no : Word) (answer : Bool) :
    let out := selected yes no answer
    (Program.primitive (choiceWriter yes no)).Runs [answer] (out.length+1) out := by
  let out := selected yes no answer
  have run := writer_suffix yes no answer out.reverse [] (Nat.zero_le _)
    (by simp only [List.nil_append]; rfl)
  have init : prefixFrame yes no answer [] (Nat.zero_le _) = (choiceWriter yes no).initial [answer] := by
    rfl
  rw [init,List.length_reverse] at run
  exact .primitive run

theorem choiceWriter_runs_choose (yes no : Word) (answer : Bool) :
    let out := if answer then yes else no
    (Program.primitive (choiceWriter yes no)).Runs [answer] (out.length+1) out :=
  choiceWriter_runs yes no answer

end WidthPaper.SignedWord

#print axioms WidthPaper.SignedWord.choiceWriter_runs_choose


