import DenseNormalizeRegisters

set_option autoImplicit false

namespace WidthPaper.ReductionComplete.Normalize

open FinalHard.Blocks ReadTwo

/-- Load one record into a sign slot and a digit slot. Temporary reversed
digits are used only while consuming the pair tags. -/
def loadLiteralAt (sign id : Bank 12) : Block 12 :=
  (takeSign sign).seq
    ((readTagAt 0 2 7 (by decide) (by decide) (by decide)).seq (move 7 id))

theorem loadLiteralAt_runs (sign id : Bank 12) (hs : sign ≠ 0) (h₀ : id ≠ 0)
    (h₇ : id ≠ 7) (hs₇ : sign ≠ 7)
    (hsid : sign ≠ id) (s : Store 12) (bit : Bool) (ds tail : Word)
    (hw : s 0 = bit::(StackLookup.field ds ++ tail)) (hst : s 7 = []) :
    (loadLiteralAt sign id).Run s (5*ds.length+5)
      (put (put (put s 0 tail) sign (bit::s sign)) id (ds++s id)) := by
  let mid := put (put s 0 (StackLookup.field ds ++ tail)) sign (bit::s sign)
  have rd := takeSign_runs sign hs s bit (StackLookup.field ds ++ tail) hw
  have midInput : mid 0 = StackLookup.field ds ++ tail := by simp [mid,put,Ne.symm hs]
  have midTemp : mid 7 = [] := by simp [mid,put,Ne.symm hs₇,hst]
  have tag := readTagAt_runs 0 2 7 (by decide) (by decide) (by decide) mid ds tail midInput
  let next := put (put mid 0 tail) 7 ds.reverse
  rw [midTemp,List.append_nil] at tag
  have htmp : next 7 = ds.reverse := by simp [next]
  have hdst : next id = s id := by simp [next,mid,put,h₇,h₀,Ne.symm hsid]
  have mv := move_run 7 id h₇ next
  rw [htmp,hdst,List.length_reverse,List.reverse_reverse] at mv
  have run := Block.seq_run rd (Block.seq_run tag mv)
  have e : put (put next 7 []) id (ds++s id) =
      put (put (put s 0 tail) sign (bit::s sign)) id (ds++s id) := by
    funext j
    by_cases a : j = id <;> by_cases b : j = sign <;>
      by_cases c : j = 0 <;> by_cases d : j = 7 <;>
      simp_all [next,mid,put]
  rw [e] at run
  have t : 2+(2*ds.length+2+(3*ds.length+1)) = 5*ds.length+5 := by omega
  rwa [t] at run

#print axioms loadLiteralAt_runs

end WidthPaper.ReductionComplete.Normalize

