import LocalRouting
import CursorHost

namespace WidthPaper.ReadTwo.Complete.PhysicalScheduler
set_option autoImplicit false

def sourceSlot (q : NumCursor) (u : Word) := (q.loc u).getD (sideSlot (bornSide q))

theorem literal_slot {q : NumCursor} {c : NumClause} {l : NumLiteral}
    (arity : c.length ≤ 2) (meet : c = [] ∨ ∃ k ∈ c, (q.loc k.2).isSome = true)
    (hl : l ∈ c) : clauseLoc q c l.2 = some (sourceSlot q l.2) := by
  cases h : q.loc l.2 with
  | none => simpa [sourceSlot,h] using assigned_new arity meet hl h
  | some s => simpa [sourceSlot,h] using (assigned_known (c := c) h)

def noMatch (q : NumCursor) (u : Word) := !(u == anchorWord q) && !(u == tipWord q)

theorem noMatch_eq (q : NumCursor) (u : Word) (hn : u ≠ []) :
    noMatch q u = (q.loc u).isNone := by
  cases q with
  | idle => simp [noMatch,anchorWord,tipWord,NumCursor.loc,hn]
  | anchor a =>
    by_cases h : u = a <;> simp [noMatch,anchorWord,tipWord,NumCursor.loc,h,hn]
  | tip a v b =>
    by_cases h : u = a <;> by_cases k : u = v <;> simp [noMatch,anchorWord,tipWord,NumCursor.loc,h,k]
    split <;> rfl

def physicalSlot (q : NumCursor) (u : Word) : Nat :=
  if u = anchorWord q then 0 else if u = tipWord q then
    (if (sideWord q).head? == some true then 2 else 1)
  else (sideSlot (bornSide q)).val

theorem physicalSlot_eq (q : NumCursor) (u : Word) (hn : u ≠ []) :
    physicalSlot q u = (sourceSlot q u).val := by
  cases q with
  | idle => simp [physicalSlot,sourceSlot,anchorWord,tipWord,NumCursor.loc,hn]
  | anchor a => by_cases h : u = a <;> simp [physicalSlot,sourceSlot,anchorWord,tipWord,NumCursor.loc,h,hn]
  | tip a v b =>
    cases b <;> by_cases h : u = a <;> by_cases k : u = v <;>
      simp [physicalSlot,sourceSlot,anchorWord,tipWord,sideWord,NumCursor.loc,sideSlot,h,k] <;> split <;> rfl

theorem numbered_digit (r : Row) (i : Fin 3) :
    (StackKey.rowNumber r).val.testBit i.val = r i := by
  have id (j : Fin 8) : StackKey.rowNumber (rowAt j) = j := by fin_cases j <;> rfl
  exact congrFun (StackKey.rowNumber_injective (id (StackKey.rowNumber r))) i

#print axioms literal_slot
#print axioms physicalSlot_eq
#print axioms numbered_digit
end WidthPaper.ReadTwo.Complete.PhysicalScheduler
