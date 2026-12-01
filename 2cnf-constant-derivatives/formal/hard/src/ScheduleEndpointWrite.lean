import ScheduleRectangleEdges

set_option autoImplicit false

namespace WidthPaper.ReductionComplete.Normalize

open FinalHard.Blocks StackWire ReadTwo

def writeEndpoint {d : Nat} (src dst tmp : Bank d) : Block d :=
  (copyForward src dst tmp).seq
    ((copyForward src dst tmp).seq (changeOne dst (.push false)))

theorem ordinalField_marks (v : Nat) : ordinalField v = marks (2*v)++[false] := by
  induction v with
  | zero => rfl
  | succ v ih =>
    change StackLookup.field (true::marks v) = _
    rw [StackLookup.field,show StackLookup.field (marks v) = _ from ih,
      show 2*(v+1) = 2*v+1+1 by omega,← marks_cons,← marks_cons]
    rfl

theorem ordinalReverse (v : Nat) : (ordinalField v).reverse = false::marks (2*v) := by
  rw [ordinalField_marks,List.reverse_append,marks_rev]
  rfl

theorem writeEndpoint_runs {d : Nat} (src dst tmp : Bank d)
    (sd : src ≠ dst) (st : src ≠ tmp) (dt : dst ≠ tmp)
    (s : Store d) (v : Nat) (read : s src = marks v) (blank : s tmp = []) :
    (writeEndpoint src dst tmp).Run s (12*v+6)
      (put s dst ((ordinalField v).reverse++s dst)) := by
  let q := put s dst (marks v++s dst)
  have A := copyForward_runs src dst tmp sd st dt s blank
  rw [read,marks_len] at A
  have B := copyForward_runs src dst tmp sd st dt q ((put_other _ dt.symm _).trans blank)
  rw [show q src = marks v from (put_other _ sd _).trans read,marks_len,show q dst = _ from put_here ..] at B
  have dbl : marks v++(marks v++s dst) = marks (2*v)++s dst := by
    rw [← List.append_assoc,marks_concat,Nat.two_mul]
  rw [dbl,show put q dst (marks (2*v)++s dst) = put s dst (marks (2*v)++s dst) from put_again ..] at B
  let r := put s dst (marks (2*v)++s dst)
  have C := changeOne_run dst (.push false) r
  rw [show r dst = _ from put_here ..,
    show StackOp.apply (.push false) (marks (2*v)++s dst) = false::(marks (2*v)++s dst) from rfl,
    show put r dst (false::(marks (2*v)++s dst)) = put s dst (false::(marks (2*v)++s dst)) from put_again ..,
    ← List.cons_append,← ordinalReverse] at C
  rw [show 12*v+6 = (6*v+2)+((6*v+2)+2) by omega]
  exact Block.seq_run A (Block.seq_run B C)

#print axioms writeEndpoint_runs

end WidthPaper.ReductionComplete.Normalize
