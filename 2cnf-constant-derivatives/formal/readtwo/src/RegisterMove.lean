import BlockControl

namespace WidthPaper.ReadTwo.Complete.StackBlocks
set_option autoImplicit false

def set (r : Bank Word) (j : R) (w : Word) := Function.update r j w

theorem push_spec (r : Bank Word) (j : R) (b : Bool) :
    Exec (push j b) r 1 (set r j (b::r j)) := by
  have e : applyOps (writes [(j,.push b)]) r = set r j (b::r j) := by
    funext k
    by_cases h : k = j
    · subst k; simp [writes,applyOps,set,StackOp.apply]
    · simp [writes,applyOps,set,StackOp.apply,h,Ne.symm h,Function.update_of_ne]
  exact e ▸ exe_atom (fun _ => writes [(j,.push b)]) r

theorem pop_spec (r : Bank Word) (j : R) :
    Exec (pop j) r 1 (set r j (r j).tail) := by
  have e : applyOps (writes [(j,.pop)]) r = set r j (r j).tail := by
    funext k
    by_cases h : k = j
    · subst k; simp [writes,applyOps,set,StackOp.apply]
    · simp [writes,applyOps,set,StackOp.apply,h,Ne.symm h,Function.update_of_ne]
  exact e ▸ exe_atom (fun _ => writes [(j,.pop)]) r

theorem moveTop_spec (r : Bank Word) (i j : R) (ij : i ≠ j) (b : Bool) (tail : Word)
    (hr : r i = b::tail) :
    Exec (moveTop i j) r 1 (set (set r i tail) j (b::r j)) := by
  have e : applyOps (writes [(i,.pop),(j,.push (((tops r) i).getD false))]) r =
      set (set r i tail) j (b::r j) := by
    funext k
    by_cases hi : k = i
    · subst k; simp [writes,applyOps,set,StackOp.apply,ij,Function.update_of_ne,hr]
    by_cases hj : k = j
    · subst k; simp [writes,applyOps,set,StackOp.apply,ij,tops,hr]
    · simp [writes,applyOps,set,StackOp.apply,Function.update_of_ne,hi,hj,Ne.symm hi,Ne.symm hj]
  exact e ▸ exe_atom _ r

/-- A full reversal costs precisely three instructions per stack symbol
and one final test, independent of all other register contents. -/
theorem reverse_spec (r : Bank Word) (i j : R) (ij : i ≠ j) :
    Exec (reverseOnto i j) r (3*(r i).length+1) (set (set r i []) j ((r i).reverse++r j)) := by
  generalize hr : r i = xs
  induction xs generalizing r with
  | nil =>
    have done := exe_stop (occupied i) (moveTop i j) r (by simp [occupied,tops,hr])
    have same : set (set r i []) j (([] : Word).reverse++r j) = r := by
      funext k
      by_cases h : k = j
      · subst k; simp [set]
      by_cases g : k = i
      · subst k; simp [set,Function.update_of_ne,h,hr]
      · simp [set,Function.update_of_ne,h,g]
    exact same.symm ▸ done
  | cons b xs ih =>
    let s := set (set r i xs) j (b::r j)
    have hs : s i = xs := by simp [s,set,Function.update_of_ne,ij]
    have next := exe_again (occupied i) (moveTop i j) (by simp [occupied,tops,hr])
      (moveTop_spec r i j ij b xs hr) (ih s hs)
    have post : set (set s i []) j (xs.reverse++s j) =
        set (set r i []) j ((b::xs).reverse++r j) := by
      funext k
      by_cases h : k = j
      · subst k; simp [s,set,List.reverse_cons,List.append_assoc]
      by_cases g : k = i
      · subst k; simp [s,set,Function.update_of_ne,h]
      · simp [s,set,Function.update_of_ne,h,g]
    rw [post] at next
    convert next using 1
    simp; omega

#print axioms reverse_spec
end WidthPaper.ReadTwo.Complete.StackBlocks
