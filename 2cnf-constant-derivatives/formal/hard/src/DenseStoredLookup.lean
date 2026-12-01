import DensePrimitiveBlock
import DensePhysicalCopy
import DenseCollectKeys
import DenseRankQuery
import DenseTableWord

set_option autoImplicit false

namespace WidthPaper.ReductionComplete.Normalize

open ReadTwo FinalHard.Blocks

def lookupBank : Bank 3 ↪ Bank 12 :=
  ⟨fun j => ⟨j.val,by have h := j.isLt; omega⟩,fun _ _ h => Fin.ext (congrArg (fun q : Bank 12 => q.val) h)⟩

/-- Read a loaded key on bank 6 against the rank table on bank 5.
The table remains available for subsequent clause fields. -/
def storedLookup : Block 12 :=
  (StackWire.copyForward 5 0 8).seq
    ((emitKeyAt 6 7 8 (by decide) (by decide) (by decide)).seq
      ((move 7 0).seq (StackWire.liftBlock lookupBank (StackWire.asBlock StackLookup.machine))))

def rankRegisters (outside : Store 12) (tab key : Word) : Store 12 := fun j =>
  if j.val = 5 then tab else if j.val = 6 then key
  else if j.val ≤ 8 then [] else outside j

theorem storedLookup_runs (out : Store 12) (key : Word) (rows : List (Word × Word)) :
    let tab := rows.flatMap StackLookup.record
    ∃ t ≤ 9*tab.length+25*key.length+30, ∃ z,
      storedLookup.Run (rankRegisters out tab key) t z ∧
      z 1 = StackLookup.outputWord (StackLookup.lookup key rows) ∧
      z 5 = tab ∧ ∀ j : Bank 12, 9 ≤ j.val → z j = out j := by
  dsimp only
  let tab := rows.flatMap StackLookup.record
  let s := rankRegisters out tab key
  let base := rankRegisters out tab []
  let x := put s 0 tab
  let y := put (put x 6 []) 7 (StackLookup.field key).reverse
  let i := StackLookup.inputWord key rows
  have cop := StackWire.copyForward_runs (5 : Bank 12) 0 8 (by decide) (by decide)
    (by decide) s rfl
  have fst : (StackWire.copyForward 5 0 8).Run s (6*tab.length+2) x := by
    simpa only [show s 5 = tab from rfl,show s 0 = [] from rfl,List.append_nil] using cop
  have emitter := emitKeyAt_runs 6 7 8 (by decide) (by decide) (by decide) x
  have snd : (emitKeyAt 6 7 8 (by decide) (by decide) (by decide)).Run x
      (2*key.length+2) y := by
    simpa only [show x 6 = key from rfl,show x 7 = [] from rfl,List.append_nil] using emitter
  have third := move_run (k:=12) 7 0 (by decide) y
  have initAt (p : Bank 3) : (StackLookup.machine.initial i).stack p = put base 0 i (lookupBank p) := by
    fin_cases p <;> rfl
  have initial : StackWire.liftStore lookupBank base (StackLookup.machine.initial i).stack =
      put base 0 i := by
    funext j
    by_cases fit : j.val < 5
    · let p : Bank 3 := ⟨j.val,fit⟩
      have e : lookupBank p = j := rfl
      rw [← e,StackWire.liftStore_at]
      exact initAt p
    · have empty : StackWire.location lookupBank j = none := by
        cases h : StackWire.location lookupBank j with
        | none => rfl
        | some p =>
          have e := congrArg Fin.val (StackWire.location_some lookupBank h)
          change p.val = j.val at e
          exact False.elim (fit (e ▸ (show p.val < 5 from p.isLt)))
      have ne : j ≠ 0 := fun h => fit (h.symm ▸ (by decide : (0 : Bank 12).val < 5))
      rw [put_other _ ne]
      simp [StackWire.liftStore,empty]
  have dest : put (put y 7 []) 0 ((y 7).reverse++y 0) =
      StackWire.liftStore lookupBank base (StackLookup.machine.initial i).stack := by
    rw [initial,show y 7 = (StackLookup.field key).reverse from rfl,List.reverse_reverse]
    funext j
    fin_cases j <;> rfl
  rw [dest,show y 7 = (StackLookup.field key).reverse from rfl,List.length_reverse] at third
  obtain ⟨u,hu,raw⟩ := StackLookup.program_runs key rows
  have raw' : StackLookup.machine.Runs (StackLookup.machine.initial i) u
      (StackLookup.outputWord (StackLookup.lookup key rows)) := by
    cases raw
    assumption
  obtain ⟨z,run,hz,keeps⟩ := StackWire.primitive_on_banks lookupBank base raw'
  have e₅ : z 5 = tab := keeps _ (fun j h => by
    have eq := congrArg Fin.val h
    have lt : j.val < 5 := j.isLt
    change j.val = 5 at eq
    omega)
  refine ⟨6*tab.length+2+(2*key.length+2+(3*(StackLookup.field key).length+1+u)),
    ?_,z,Block.seq_run fst (Block.seq_run snd (Block.seq_run third run)),hz,e₅,?_⟩
  · have hfield (w : Word) : (StackLookup.field w).length = 2*w.length+1 := by
      induction w with
      | nil => rfl
      | cons b bs ih =>
        simp only [StackLookup.field,List.length_cons,ih]
        omega
    have e : i.length = (StackLookup.field key).length+tab.length := List.length_append
    change u ≤ 3*i.length+4 at hu
    change 6*tab.length+2+(2*key.length+2+(3*(StackLookup.field key).length+1+u)) ≤
      9*tab.length+25*key.length+30
    rw [hfield] at e ⊢
    omega
  · intro j hj
    have ne : ∀ p : Bank 3, lookupBank p ≠ j := by
      intro p eq
      have same := congrArg Fin.val eq
      have lt : p.val < 5 := p.isLt
      change p.val = j.val at same
      omega
    rw [keeps j ne]
    have n₅ : j.val ≠ 5 := by omega
    have n₆ : j.val ≠ 6 := by omega
    have no : ¬j.val ≤ 8 := by omega
    simp [base,rankRegisters,n₅,n₆,no]

#print axioms storedLookup_runs

end WidthPaper.ReductionComplete.Normalize

