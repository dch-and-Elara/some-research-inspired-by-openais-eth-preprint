import NumericEvents

namespace WidthPaper.ReadTwo.Complete

set_option autoImplicit false

def rowAt (j : Fin 8) : Row :=
  fun k => j.val.testBit k.val

private theorem rowNumber_rowAt (j : Fin 8) : StackKey.rowNumber (rowAt j) = j := by
  fin_cases j <;> rfl

def tableBits (f : Table) : Word := (List.finRange 8).map (fun i => f (rowAt i))

private theorem foldBit_lt {α : Type} (f : α → Bool) (xs : List α) :
    xs.foldr (fun i acc => Nat.bit (f i) acc) 0 < 2^xs.length := by
  induction xs with
  | nil => exact Nat.zero_lt_one
  | cons x xs ih =>
    simp only [List.foldr_cons,List.length_cons,pow_succ]
    calc
      _ < Nat.bit false (2^xs.length) := Nat.bit_lt_bit _ _ ih
      _ = _ := Nat.mul_comm _ _

def packTable (f : Table) : Fin 256 :=
  ⟨(List.finRange 8).foldr (fun i acc => Nat.bit (f (rowAt i)) acc) 0, by
    simpa only [List.length_finRange,show 2^8 = 256 by decide] using
      foldBit_lt (fun i => f (rowAt i)) (List.finRange 8)⟩
private theorem test_mark (j : Fin 8) (f : Table) :
    (packTable f).val.testBit j.val = f (rowAt j) := by
  fin_cases j <;>
    simp only [packTable] <;>
    rw [show (List.finRange 8 : List (Fin 8)) = [0,1,2,3,4,5,6,7] by decide] <;>
    simp [Nat.testBit_bit_succ]

theorem unpackTable (f : Table) : StackKey.tableAt (packTable f) = f := by
  funext r
  rw [StackKey.tableAt,test_mark]
  have e : rowAt (StackKey.rowNumber r) = r :=
    StackKey.rowNumber_injective (rowNumber_rowAt _)
  rw [e]

def eventNumber : Event → EventCode
  | .introduce j => ⟨j.val,by have := j.isLt; omega⟩
  | .forget j => ⟨j.val+3,by have := j.isLt; omega⟩
  | .clause f => ⟨(packTable f).val+6,by have := (packTable f).isLt; omega⟩

theorem decode_eventNumber (e : Event) : decodeEvent (eventNumber e) = e := by
  cases e with
  | introduce j => simp [decodeEvent,eventNumber,j.isLt]
  | forget j =>
    have h₀ : ¬j.val+3 < 3 := by omega
    have h₁ : j.val+3 < 6 := by have := j.isLt; omega
    simp [decodeEvent,eventNumber,h₀,h₁]
  | clause f =>
    have h₀ : ¬(packTable f).val+6 < 3 := by omega
    have h₁ : ¬(packTable f).val+6 < 6 := by omega
    have he : (⟨(packTable f).val+6-6,by have := (packTable f).isLt; omega⟩ : Fin 256) =
        packTable f := Fin.ext (Nat.add_sub_cancel _ _)
    unfold decodeEvent eventNumber
    simp only [dif_neg h₀,dif_neg h₁,he,unpackTable]

theorem eventNumber_decode (c : EventCode) : eventNumber (decodeEvent c) = c := by
  unfold decodeEvent
  split
  · rfl
  split
  · rename_i h₀ h₁
    change (⟨c.val-3+3,_⟩ : EventCode) = c
    apply Fin.ext
    change c.val-3+3 = c.val
    omega
  · rename_i h₀ h₁
    let j : Fin 256 := ⟨c.val-6,by have := c.isLt; omega⟩
    have e : packTable (StackKey.tableAt j) = j := StackKey.tableAt_injective (unpackTable _)
    have he : eventNumber (.clause (StackKey.tableAt j)) = c := by
      change (⟨(packTable (StackKey.tableAt j)).val+6,_⟩ : EventCode) = c
      apply Fin.ext
      change (packTable (StackKey.tableAt j)).val+6 = c.val
      rw [e]
      change c.val-6+6 = c.val
      omega
    exact he

@[simp] theorem matched_concrete (e : Event) : matchingCode e = eventNumber e := by
  have a := matchingCode_spec e
  have h := congrArg eventNumber a
  simpa only [eventNumber_decode] using h

#print axioms decode_eventNumber
#print axioms eventNumber_decode
end WidthPaper.ReadTwo.Complete
