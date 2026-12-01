import DenseStackPlacement

set_option autoImplicit false

namespace WidthPaper.ReductionComplete.StackWire

open FinalHard.Blocks

def duplicateTo {k : Nat} (a b : Bank k) (j : Bank k) : Option (Bool → Bool) :=
  if j = a ∨ j = b then some id else none

/-- Append an unchanged copy of the source to the destination, restoring
the source and consuming the empty temporary bank. -/
def copyForward {k : Nat} (src dst tmp : Bank k) : Block k :=
  (move src tmp).seq (all tmp (duplicateTo src dst))

theorem copyForward_runs {k : Nat} (src dst tmp : Bank k) (a : src ≠ dst)
    (b : src ≠ tmp) (c : dst ≠ tmp) (s : Store k) (empty : s tmp = []) :
    (copyForward src dst tmp).Run s (6*(s src).length+2)
      (put s dst (s src++s dst)) := by
  let mid := put (put s src []) tmp (s src).reverse
  have first := move_run src tmp (Ne.symm b) s
  simp only [empty,List.append_nil] at first
  have second := all_run tmp (duplicateTo src dst) mid
  have t : mid tmp = (s src).reverse := put_here ..
  have e : scanned tmp (duplicateTo src dst) mid (mid tmp) [] =
      put s dst (s src++s dst) := by
    funext j
    by_cases x : j = tmp
    · subst j
      simp [scanned,put,empty,Ne.symm c]
    · rw [scanned_other _ _ x]
      by_cases y : j = src
      · subst j
        simp [duplicateTo,mid,put,a,b]
      · by_cases z : j = dst
        · subst j
          simp [duplicateTo,mid,put,c,Ne.symm a]
        · simp [duplicateTo,mid,put,x,y,z]
  rw [e,t,List.length_reverse] at second
  have run := Block.seq_run first second
  have time : 3*(s src).length+1+(3*(s src).length+1) = 6*(s src).length+2 := by omega
  rwa [time] at run

#print axioms copyForward_runs

end WidthPaper.ReductionComplete.StackWire

