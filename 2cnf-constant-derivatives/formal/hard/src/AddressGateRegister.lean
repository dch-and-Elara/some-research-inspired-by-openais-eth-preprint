import DensePhysicalCopy

set_option autoImplicit false

namespace WidthPaper.ReductionComplete.Normalize

open FinalHard.Blocks StackWire

/-- Replace the destination by the source word, preserving the source.
Emitters use this operation to load real operands or retain a fresh
register ordinal without allocating any input-dependent bank. -/
def assignBank {k : Nat} (src dst tmp : Bank k) : Block k :=
  (clear dst).seq (copyForward src dst tmp)

theorem assignBank_runs {k : Nat} (src dst tmp : Bank k)
    (sd : src ≠ dst) (st : src ≠ tmp) (dt : dst ≠ tmp)
    (s : Store k) (zero : s tmp = []) :
    (assignBank src dst tmp).Run s (3*(s dst).length+1+(6*(s src).length+2))
      (put s dst (s src)) := by
  let m := put s dst []
  have clean := clear_run dst s
  have tmpClear : m tmp = [] := (put_other _ dt.symm _).trans zero
  have copy := copyForward_runs src dst tmp sd st dt m tmpClear
  rw [show m src = s src from put_other _ sd _,show m dst = [] from put_here ..,
    List.append_nil,show put m dst (s src) = put s dst (s src) from put_again ..] at copy
  exact Block.seq_run clean copy

#print axioms assignBank_runs

end WidthPaper.ReductionComplete.Normalize

