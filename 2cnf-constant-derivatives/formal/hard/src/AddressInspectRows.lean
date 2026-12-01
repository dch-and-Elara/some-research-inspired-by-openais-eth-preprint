import AddressCountRows
import DensePhysicalCopy

set_option autoImplicit false

namespace WidthPaper.ReductionComplete.Normalize

open ReadTwo FinalHard.Blocks StackWire

/-- Read every tagged row, retaining its count, the last decoded key,
and an unchanged copy of the complete table. -/
def addressInspection (input saved latest : Word) (n : Nat) : Store 12 := fun j =>
  if j = 0 then input else if j = 8 then saved else if j = 3 then latest
  else if j = 1 then marks n else []

private def inspectRow : Block 12 :=
  (readTagAt 0 2 7 (by decide) (by decide) (by decide)).seq
    ((clear 3).seq ((move 7 3).seq (changeOne 1 (.push true))))

private def inspectTable : Block 12 := Block.loop (nonempty 0) inspectRow

def retainAddressRows : Block 12 := (copyForward 0 8 10).seq inspectTable

private theorem inspectRow_runs (row tail saved previous : Word) (n : Nat) :
    ∃ t ≤ 5*row.length+3*previous.length+6,
      inspectRow.Run (addressInspection (StackLookup.field row++tail) saved previous n) t
        (addressInspection tail saved row (n+1)) := by
  let s := addressInspection (StackLookup.field row++tail) saved previous n
  let m := put (addressInspection tail saved previous n) 7 row.reverse
  let q := put (addressInspection tail saved [] n) 7 row.reverse
  let ready := addressInspection tail saved row n
  have read := readTagAt_runs 0 2 7 (by decide) (by decide) (by decide) s row tail rfl
  have shape : put (put s 0 tail) 7 (row.reverse++s 7) = m := by
    rw [show s 7 = [] from rfl,List.append_nil]
    funext j
    fin_cases j <;> rfl
  rw [shape] at read
  have clearOld := clear_run 3 m
  have m3 : m 3 = previous := rfl
  have drop : put m 3 [] = q := by
    funext j
    fin_cases j <;> rfl
  rw [m3,drop] at clearOld
  have transfer := move_run (k:=12) 7 3 (by decide) q
  rw [show q 7 = row.reverse from rfl,show q 3 = [] from rfl,
    List.length_reverse,List.reverse_reverse,List.append_nil] at transfer
  have shape₂ : put (put q 7 []) 3 row = ready := by
    funext j
    fin_cases j <;> rfl
  rw [shape₂] at transfer
  have inc := changeOne_run (k:=12) 1 (.push true) ready
  have result : put ready 1 (StackOp.apply (.push true) (ready 1)) =
      addressInspection tail saved row (n+1) := by
    funext j
    fin_cases j <;> rfl
  rw [result] at inc
  exact ⟨_,by omega,Block.seq_run read (Block.seq_run clearOld (Block.seq_run transfer inc))⟩

theorem inspectTable_runs (rows : List Word) (saved previous : Word) (n U : Nat)
    (pl : previous.length ≤ U) (lim : ∀ w ∈ rows, w.length ≤ U) :
    ∃ t ≤ (8*U+7)*rows.length+1,
      inspectTable.Run (addressInspection (taggedRows rows) saved previous n) t
        (addressInspection [] saved (rows.getLastD previous) (n+rows.length)) := by
  induction rows generalizing n previous with
  | nil =>
    simpa [taggedRows] using (show ∃ t ≤ 1, inspectTable.Run (addressInspection [] saved previous n)
      t (addressInspection [] saved previous n) from ⟨1,le_rfl,Block.loop_done rfl⟩)
  | cons row rows ih =>
    obtain ⟨a,ha,first⟩ := inspectRow_runs row (taggedRows rows) saved previous n
    have rowLen := lim row List.mem_cons_self
    obtain ⟨b,hb,rest⟩ := ih row (n+1) rowLen (fun w hw => lim w (List.mem_cons_of_mem _ hw))
    have go : nonempty 0 (tops (addressInspection (StackLookup.field row++taggedRows rows)
        saved previous n)) = true := by cases row <;> rfl
    have run := Block.loop_step go first rest
    refine ⟨a+b+1,?_,?_⟩
    · simp only [List.length_cons,Nat.mul_add,Nat.mul_one]
      omega
    · have e₁ : (row::rows).getLastD previous = rows.getLastD row := by cases rows <;> rfl
      have e₂ : n+1+rows.length = n+(row::rows).length := by simp only [List.length_cons]; omega
      simpa only [taggedRows,List.flatMap_cons,e₁,e₂] using run

theorem retainAddressRows_runs (rows : List Word) (U : Nat) (lim : ∀ w ∈ rows, w.length ≤ U) :
    ∃ t ≤ 6*(taggedRows rows).length+2+(8*U+7)*rows.length+1,
      retainAddressRows.Run (addressInspection (taggedRows rows) [] [] 0) t
        (addressInspection [] (taggedRows rows) (rows.getLastD []) rows.length) := by
  let old := addressInspection (taggedRows rows) [] [] 0
  have copy := copyForward_runs (0 : Bank 12) 8 10 (by decide) (by decide) (by decide) old rfl
  rw [show old 0 = taggedRows rows from rfl,show old 8 = [] from rfl,List.append_nil] at copy
  have fmt : put old 8 (taggedRows rows) = addressInspection (taggedRows rows) (taggedRows rows) [] 0 := by
    funext j
    fin_cases j <;> rfl
  rw [fmt] at copy
  obtain ⟨u,hu,scan⟩ := inspectTable_runs rows (taggedRows rows) [] 0 U (Nat.zero_le _) lim
  rw [Nat.zero_add] at scan
  exact ⟨6*(taggedRows rows).length+2+u,by omega,Block.seq_run copy scan⟩

/-- Retain the table in reverse orientation for writes to its end. -/
def retainReverseRows : Block 12 :=
  (all 0 (duplicateTo 8 10)).seq ((move 10 0).seq inspectTable)

theorem retainReverseRows_runs (rows : List Word) (U : Nat) (lim : ∀ w ∈ rows, w.length ≤ U) :
    ∃ t ≤ 6*(taggedRows rows).length+2+(8*U+7)*rows.length+1,
      retainReverseRows.Run (addressInspection (taggedRows rows) [] [] 0) t
        (addressInspection [] (taggedRows rows).reverse (rows.getLastD []) rows.length) := by
  let w := taggedRows rows
  let s := addressInspection w [] [] 0
  let m := put (addressInspection [] w.reverse [] 0) 10 w.reverse
  have copy := all_run (0 : Bank 12) (duplicateTo 8 10) s
  have format : scanned 0 (duplicateTo 8 10) s (s 0) [] = m := by
    funext j
    fin_cases j <;> simp [m,s,scanned,duplicateTo,addressInspection,put]
  rw [format,show s 0 = w from rfl] at copy
  have restore := move_run (k:=12) 10 0 (by decide) m
  rw [show m 10 = w.reverse from rfl,show m 0 = [] from rfl,
      List.length_reverse,List.reverse_reverse,List.append_nil] at restore
  have form : put (put m 10 []) 0 w = addressInspection w w.reverse [] 0 := by
    funext j
    fin_cases j <;> rfl
  rw [form] at restore
  obtain ⟨u,hu,scan⟩ := inspectTable_runs rows w.reverse [] 0 U (Nat.zero_le _) lim
  rw [Nat.zero_add] at scan
  refine ⟨3*w.length+1+(3*w.length+1+u),?_,Block.seq_run copy (Block.seq_run restore scan)⟩
  change _ ≤ 6*w.length+2+(8*U+7)*rows.length+1
  omega

#print axioms retainAddressRows_runs
#print axioms retainReverseRows_runs

end WidthPaper.ReductionComplete.Normalize

