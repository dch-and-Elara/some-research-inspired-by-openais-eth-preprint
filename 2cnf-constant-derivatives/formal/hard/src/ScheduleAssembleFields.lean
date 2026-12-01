import ScheduleBagFields
import SchedulePullBank

set_option autoImplicit false

namespace WidthPaper.ReductionComplete.Normalize

open FinalHard.Blocks StackWire ReadTwo

inductive FieldSource (d : Nat)
  | number (src : Bank d)
  | reversed (src : Bank d)

private def fieldAssemblyStore (out : Word) : Store 12 :=
  fun j => if j = 8 then out else []

private def appendAssembledField {d : Nat} (fld : FieldSource d) : Block (d+14) :=
  match fld with
  | .reversed src => pullBank src (8 : Bank 12) 9
  | .number src =>
    (pullBank src (3 : Bank 12) 9).seq (liftBlock (nextBanks d 12)
      ((copyScalarAt 3 8 7 9 (by decide) (by decide) (by decide)).seq (clear 3)))

def assembleFieldSources {d : Nat} (fs : List (FieldSource d)) : Block (d+14) :=
  fs.foldr (fun f tail => (appendAssembledField f).seq tail) Block.skip

private def fieldSourceWord {d : Nat} (s : Store d) : FieldSource d → Word
  | .number j => scalarRecord (.inr (s j).length)
  | .reversed j => (s j).reverse

private def fieldSourceCorrect {d : Nat} (s : Store d) : FieldSource d → Prop
  | .number j => s j = marks (s j).length
  | .reversed _ => True

private def fieldSourceTime {d : Nat} (s : Store d) : FieldSource d → Nat
  | .number j => 17*(s j).length+9
  | .reversed j => 6*(s j).length+2

private theorem appendAssembledField_runs {d : Nat} (s : Store d) (f : FieldSource d) (out : Word)
    (correct : fieldSourceCorrect s f) :
    (appendAssembledField f).Run (twoStores s (fieldAssemblyStore out)) (fieldSourceTime s f)
      (twoStores s (fieldAssemblyStore ((fieldSourceWord s f).reverse++out))) := by
  let q := fieldAssemblyStore out
  cases f with
  | reversed j =>
    have A := pullBank_runs j (8 : Bank 12) 9 (by decide) s q rfl
    have format : put q 8 (s j++q 8) = fieldAssemblyStore (s j++out) := by
      funext k
      fin_cases k <;> rfl
    simpa only [appendAssembledField,fieldSourceWord,fieldSourceTime,List.reverse_reverse,format] using A
  | number j =>
    let n := (s j).length
    let p := put q 3 (s j)
    let w := (scalarRecord (.inr n)).reverse++out
    let z := put p 8 w
    have A := pullBank_runs j (3 : Bank 12) 9 (by decide) s q rfl
    rw [show q 3 = [] from rfl,List.append_nil] at A
    have B := copyScalarAt_runs 3 8 7 9 (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) p n ((put_here ..).trans correct) rfl rfl
    have C := clear_run (3 : Bank 12) z
    have v : z 3 = marks n := (put_other _ (by decide : (3 : Bank 12) ≠ 8) _).trans
      ((put_here ..).trans correct)
    have fmt : put z 3 [] = fieldAssemblyStore w := by
      funext k
      fin_cases k <;> rfl
    rw [v,marks_len,fmt] at C
    have t : 17*n+9 = 6*n+2+(8*n+6+(3*n+1)) := by omega
    change ((pullBank j (3 : Bank 12) 9).seq (liftBlock (nextBanks d 12)
      ((copyScalarAt 3 8 7 9 (by decide) (by decide) (by decide)).seq (clear 3)))).Run
      (twoStores s q) (17*n+9) (twoStores s (fieldAssemblyStore w))
    rw [t]
    exact Block.seq_run A (lift_next_run s (Block.seq_run B C))

/-- Assemble the physical intermediate field word in reverse order
from numeric registers and retained reverse segments. Cost includes
each copy and numeral field write. -/
theorem assembleFieldSources_runs {d : Nat} (s : Store d) (fs : List (FieldSource d)) (out : Word)
    (correct : ∀ f ∈ fs, fieldSourceCorrect s f) :
    (assembleFieldSources fs).Run (twoStores s (fieldAssemblyStore out))
      (((fs.map (fieldSourceTime s)).sum)+1)
      (twoStores s (fieldAssemblyStore ((fs.flatMap (fieldSourceWord s)).reverse++out))) := by
  induction fs generalizing out with
  | nil => exact Block.skip_run _
  | cons f fs ih =>
    have A := appendAssembledField_runs s f out (correct _ List.mem_cons_self)
    have B := ih ((fieldSourceWord s f).reverse++out) (fun a ha => correct _ (List.mem_cons_of_mem _ ha))
    simpa only [assembleFieldSources,List.foldr_cons,List.map_cons,List.sum_cons,List.flatMap_cons,
      List.reverse_append,List.append_assoc,Nat.add_assoc] using Block.seq_run A B

#print axioms assembleFieldSources_runs

end WidthPaper.ReductionComplete.Normalize

