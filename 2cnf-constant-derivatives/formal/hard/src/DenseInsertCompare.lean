import DenseNormalizeClause
import DenseNormalizeCompare
import DenseNormalizeWrite

set_option autoImplicit false

namespace WidthPaper.ReductionComplete.Normalize

open FinalHard.Blocks ReadTwo

/-- One comparison in the sorted insertion scan. Bank 3 is the query, 4
is the pending key, and 12 carries the two Boolean results. -/
def compareKeys : Block 12 :=
  (compareAt 3 4 (by decide) (by decide) (by decide)).seq
    (compareAt 4 3 (by decide) (by decide) (by decide))

theorem compareKeys_runs (s : Store 12) (k head : Nat)
    (a : s 3 = StackHeader.payload k) (b : s 4 = StackHeader.payload head)
    (x : s 10 = []) (y : s 11 = []) :
    ∃ t ≤ 4*min (s 3).length (s 4).length+6,
      compareKeys.Run s t (put s 12 (decide (head < k)::decide (k < head)::s 12)) := by
  obtain ⟨u,hu,hr⟩ := compareAt_runs 3 4 (by decide) (by decide) (by decide) s k head a b x y
  let m := put s 12 (decide (k < head)::s 12)
  have ma : m 3 = s 3 := rfl
  have mb : m 4 = s 4 := rfl
  obtain ⟨v,hv,hs⟩ := compareAt_runs 4 3 (by decide) (by decide) (by decide)
    m head k (mb.trans b) (ma.trans a) x y
  rw [ma,mb,min_comm] at hv
  have endEq : put m 12 (decide (head < k)::m 12) =
      put s 12 (decide (head < k)::decide (k < head)::s 12) := by simp [m]
  rw [endEq] at hs
  exact ⟨u+v,by omega,Block.seq_run hr hs⟩

/-- Drop the first of the two flags temporarily into an independent
register; the insertion loop then sees both flags at top of stack. -/
def splitOrderFlags : Block 12 := Block.atom fun v j =>
  if j = 12 then .pop else if j = 11 then .push ((v 12).getD false) else .keep

theorem splitOrderFlags_runs (s : Store 12) (first second : Bool) (rest : Word)
    (fit : s 12 = first::second::rest) :
    splitOrderFlags.Run s 2 (put (put s 12 (second::rest)) 11 (first::s 11)) := by
  have run := Block.atom_run (k:=12)
    (fun v j => if j = 12 then .pop else if j = 11 then .push ((v 12).getD false) else .keep) s
  have same : update
      (fun j => if j = 12 then .pop else if j = 11 then .push ((tops s 12).getD false) else .keep) s =
       put (put s 12 (second::rest)) 11 (first::s 11) := by
    funext j
    by_cases h₁ : j = 12 <;> by_cases h₂ : j = 11 <;>
      simp_all [update,tops,StackOp.apply,put]
  exact same ▸ run

#print axioms compareKeys_runs
#print axioms splitOrderFlags_runs

end WidthPaper.ReductionComplete.Normalize

