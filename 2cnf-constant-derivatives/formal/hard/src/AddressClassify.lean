import AddressKeyStream
import AddressCountRows

set_option autoImplicit false

namespace WidthPaper.ReductionComplete.Normalize

open ReadTwo FinalHard.Blocks

inductive AddressCase
  | triviallyYes
  | emptyClause
  | useSchedule

def caseWord : AddressCase → Word
  | .triviallyYes => [false,false]
  | .emptyClause => [false,true]
  | .useSchedule => [true,false]

def addressingCase : List (List RankedLiteral) → AddressCase
  | [] => .triviallyYes
  | row::rest =>
    match row with
    | [] => .emptyClause
    | _::_ => if rest.isEmpty then .triviallyYes else .useSchedule

private def classifyState (w : Word) : Store 12 := fun j => if j = 0 then w else []

private def outputCase (c : AddressCase) : Block 12 :=
  (changeOne 1 (.push ((caseWord c)[1]?.getD false))).seq
    (changeOne 1 (.push ((caseWord c)[0]?.getD false)))

private theorem outputCase_runs (s : Store 12) (c : AddressCase) (h : s 1 = []) :
    (outputCase c).Run s 4 (put s 1 (caseWord c)) := by
  let b := (caseWord c)[1]?.getD false
  let a := (caseWord c)[0]?.getD false
  let m := put s 1 [b]
  have first : (changeOne 1 (.push b)).Run s 2 m := by
    simpa only [m,StackOp.apply,h] using changeOne_run (1 : Bank 12) (.push b) s
  have second := changeOne_run (1 : Bank 12) (.push a) m
  have word : a::b::[] = caseWord c := by cases c <;> rfl
  have last : put m 1 (StackOp.apply (.push a) (m 1)) = put s 1 (caseWord c) := by
    change put m 1 (a::m 1) = _
    rw [show m 1 = [b] from put_here ..,word]
    exact put_again ..
  rw [last] at second
  exact Block.seq_run first second

private def chooseCase : Block 12 :=
  Block.test (fun v => v 3 == some true)
    (Block.test (nonempty 0) (outputCase .useSchedule) (outputCase .triviallyYes))
    (outputCase .emptyClause)

private def checkFirst : Block 12 :=
  (readTagAt 0 2 7 (by decide) (by decide) (by decide)).seq
    ((move 7 3).seq ((changeOne 3 .pop).seq chooseCase))

def classifyAddressTable : Block 12 :=
  Block.test (nonempty 0) checkFirst (outputCase .triviallyYes)

theorem classifyAddressTable_runs (width : Nat) (rows : List (List RankedLiteral)) :
    ∃ t ≤ 3*(codedRowsWord width rows).length+12,
      classifyAddressTable.machine.Runs (classifyAddressTable.machine.initial (codedRowsWord width rows))
        t (caseWord (addressingCase rows)) := by
  let w := codedRowsWord width rows
  let s := classifyState w
  have state : (classifyAddressTable.machine.initial w).stack = s := by
    funext j
    fin_cases j <;> rfl
  have applyRun {t : Nat} {q : Store 12} {c : AddressCase}
      (r : classifyAddressTable.Run s t q) (eq : q 1 = caseWord c) :
      classifyAddressTable.machine.Runs (classifyAddressTable.machine.initial w) t (caseWord c) := by
    have e : classifyAddressTable.machine.initial w = ⟨classifyAddressTable.entry,s⟩ := by
      exact congrArg (fun st : Store 12 => (⟨classifyAddressTable.entry,st⟩ : Frame classifyAddressTable.machine)) state
    rw [e]
    exact eq ▸ r.physical
  cases rows with
  | nil =>
    exact ⟨5,by omega,applyRun (Block.test_no rfl (outputCase_runs s .triviallyYes rfl)) (put_here ..)⟩
  | cons row rest =>
    let key := paddedRowKey width row
    let tail := codedRowsWord width rest
    let m := put (put s 0 tail) 7 key.reverse
    let p := put (put m 7 []) 3 key
    let q := put p 3 key.tail
    have read := readTagAt_runs 0 2 7 (by decide) (by decide) (by decide) s key tail rfl
    rw [show s 7 = [] from rfl,List.append_nil] at read
    have mv := move_run (k:=12) 7 3 (by decide) m
    rw [show m 7 = key.reverse from put_here ..,show m 3 = [] from rfl,
      List.length_reverse,List.reverse_reverse,List.append_nil] at mv
    have drop : (changeOne 3 .pop).Run p 2 q := by
      simpa only [q,StackOp.apply,show p 3 = key from put_here ..] using changeOne_run 3 .pop p
    have choose : ∃ u ≤ 6, chooseCase.Run q u (put q 1 (caseWord (addressingCase (row::rest)))) := by
      have first : (tops q 3 == some true) = !row.isEmpty := by cases row <;> rfl
      have also : nonempty 0 (tops q) = !rest.isEmpty := by cases rest <;> rfl
      cases row with
      | nil =>
        exact ⟨5,by decide,Block.test_no first (outputCase_runs q .emptyClause rfl)⟩
      | cons l ls =>
        cases rest with
        | nil =>
          exact ⟨6,le_rfl,Block.test_yes first (Block.test_no also (outputCase_runs q .triviallyYes rfl))⟩
        | cons r rs =>
          exact ⟨6,le_rfl,Block.test_yes first (Block.test_yes also (outputCase_runs q .useSchedule rfl))⟩
    obtain ⟨u,hu,endCase⟩ := choose
    have here : nonempty 0 (tops s) = true := rfl
    have run := Block.test_yes (no := outputCase .triviallyYes) here (Block.seq_run read (Block.seq_run mv (Block.seq_run drop endCase)))
    refine ⟨2*key.length+2+(3*key.length+1+(2+u))+1,?_,applyRun run (put_here ..)⟩
    rw [show codedRowsWord width (row::rest) = StackLookup.field key++tail from rfl,List.length_append,field_length]
    omega

#print axioms classifyAddressTable_runs

end WidthPaper.ReductionComplete.Normalize

