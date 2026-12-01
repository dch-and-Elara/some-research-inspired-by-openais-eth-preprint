import DenseInputLiteral
import ReadTwoCanonicalDigits

set_option autoImplicit false

namespace WidthPaper.ReductionComplete.DenseInput

open FinalHard.Blocks ReadTwo

/-- Read the at-most-three clause length. The high bit is inferred from
the legal numeral's field length. The two arity bits are written in
stream order and one mark is pushed per following literal. -/
abbrev arity : Block 5 where
  states := 13
  entry := 0
  action q v :=
    let go (q' : Fin 13) (i o c : StackOp) := some (q',fun (j : Bank 5) =>
      if j.val = 0 then i else if j.val = 3 then o else if j.val = 2 then c else .keep)
    match q.val,v 0 with
    | 0,some true => go 1 .pop .keep .keep
    | 1,some false => go 2 .pop .keep .keep
    | 1,some true => go 3 .pop .keep .keep
    | 2,some false => go 4 .pop (.push false) .keep
    | 2,some true => go 4 .pop (.push true) (.push true)
    | 3,some false => go 5 .pop .keep .keep
    | 5,some true => go 6 .pop .keep .keep
    | 6,some false => go 7 .pop (.push false) (.push true)
    | 6,some true => go 8 .pop (.push true) (.push true)
    | 7,_ => go 12 .keep (.push true) (.push true)
    | 8,_ => go 9 .keep (.push true) (.push true)
    | 9,_ => go 12 .keep .keep (.push true)
    | 4,_ => go 12 .keep (.push false) .keep
    | _,_ => none

private def arityCost (n : Nat) : Nat := if n ≤ 1 then 5 else if n = 2 then 7 else 8

theorem arity_runs (base : Store 5) (n : Nat) (ok : n ≤ 3) (tail acc : Word) :
    arity.Run (view base (natWord n ++ tail) acc [] []) (arityCost n)
      (view base tail ((arityBits n).reverse++acc) (marks n) []) := by
  have eq : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 := by omega
  rcases eq with rfl | rfl | rfl | rfl
  all_goals
    cases tail <;>
      repeat (first | apply Block.Exec.step (by rfl) | exact Block.Exec.done rfl)
  all_goals
    refine (show _ from ?_)
    first
    | exact Block.Exec.done rfl
    | refine Eq.rec (motive := fun store _ => arity.Exec 12 store 1 _) (Block.Exec.done rfl) ?_
      funext j
      fin_cases j <;> rfl

def clause : Block 5 := arity.seq emitLiterals

theorem clause_runs {n : Nat} (base : Store 5) (c : List (Literal n))
    (ok : c.length ≤ 3) (tail acc : Word) :
    ∃ t ≤ 3*(listWord literalWord c).length+9,
      clause.Run (view base (listWord literalWord c ++ tail) acc [] []) t
        (view base tail ((clauseRecord c).reverse++acc) [] []) := by
  obtain ⟨t,ht,hr⟩ := literals_runs base c tail ((arityBits c.length).reverse++acc)
  have run := Block.seq_run
    (arity_runs base c.length ok (c.flatMap literalWord ++ tail) acc) hr
  have ar : arityCost c.length ≤ 8 := by unfold arityCost; split <;> (try split) <;> omega
  refine ⟨arityCost c.length+t,?_,?_⟩
  · simp only [listWord,List.length_append]
    omega
  · simpa only [clauseRecord,listWord,List.append_assoc,List.reverse_append] using run

#print axioms arity_runs
#print axioms clause_runs

end WidthPaper.ReductionComplete.DenseInput

