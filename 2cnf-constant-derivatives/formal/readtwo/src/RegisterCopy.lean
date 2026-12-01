import RegisterMove

namespace WidthPaper.ReadTwo.Complete.StackBlocks
set_option autoImplicit false
set_option maxHeartbeats 2000000

def mirror (fromReg a b : R) := atom fun t =>
    writes [(fromReg,.pop),(a,.push ((t fromReg).getD false)),(b,.push ((t fromReg).getD false))]

private theorem mirror_one (i a b : R) (ia : i ≠ a) (ib : i ≠ b) (ab : a ≠ b)
    (r : Bank Word) (x : Bool) (xs : Word) (source : r i = x::xs) :
    Exec (mirror i a b) r 1 (set (set (set r i xs) a (x::r a)) b (x::r b)) := by
  have h := exe_atom (fun t => writes [(i,.pop),(a,.push ((t i).getD false)),(b,.push ((t i).getD false))]) r
  convert h using 2
  funext k
  by_cases ki : k = i
  · subst k; simp [applyOps,writes,set,StackOp.apply,Function.update_of_ne,ia,ib,source]
  by_cases ka : k = a
  · subst k; simp [applyOps,writes,set,StackOp.apply,Function.update_of_ne,ia,ab,tops,source]
  by_cases kb : k = b
  · subst k; simp [applyOps,writes,set,StackOp.apply,ib,ab,tops,source]
  · simp [applyOps,writes,set,StackOp.apply,Function.update_of_ne,ki,ka,kb,Ne.symm ki,Ne.symm ka,Ne.symm kb]

private theorem mirror_loop (i a b : R) (ia : i ≠ a) (ib : i ≠ b) (ab : a ≠ b)
    (r : Bank Word) :
    Exec (loop (occupied i) (mirror i a b)) r (3*(r i).length+1)
      (set (set (set r i []) a ((r i).reverse++r a)) b ((r i).reverse++r b)) := by
  generalize source : r i = xs
  induction xs generalizing r with
  | nil =>
    have done := exe_stop (occupied i) (mirror i a b) r (by simp [occupied,tops,source])
    have eq : set (set (set r i []) a (([] : Word).reverse++r a)) b (([] : Word).reverse++r b) = r := by
      funext k
      by_cases ki : k = i
      · subst k; simp [set,ia,ib,Function.update_of_ne,source]
      by_cases ka : k = a
      · subst k; simp [set,ab,Function.update_of_ne]
      by_cases kb : k = b
      · subst k; simp [set]
      · simp [set,ki,ka,kb,Function.update_of_ne]
    rw [eq]
    exact done
  | cons x xs ih =>
    let s := set (set (set r i xs) a (x::r a)) b (x::r b)
    have st : s i = xs := by simp [s,set,ia,ib,Function.update_of_ne]
    have next := exe_again (occupied i) (mirror i a b) (by simp [occupied,tops,source])
      (mirror_one i a b ia ib ab r x xs source) (ih s st)
    have eq : set (set (set s i []) a (xs.reverse++s a)) b (xs.reverse++s b) =
        set (set (set r i []) a ((x::xs).reverse++r a)) b ((x::xs).reverse++r b) := by
      funext k
      by_cases ki : k = i
      · subst k; simp [set,ia,ib,Function.update_of_ne]
      by_cases ka : k = a
      · subst k; simp [s,set,ab,Function.update_of_ne,List.reverse_cons,List.append_assoc]
      by_cases kb : k = b
      · subst k; simp [s,set,List.reverse_cons,List.append_assoc]
      · simp [s,set,ki,ka,kb,Function.update_of_ne]
    rw [eq] at next
    convert next using 1
    simp; omega

theorem duplicate_spec (r : Bank Word) (i temp dest : R) (it : i ≠ temp) (id : i ≠ dest)
    (td : temp ≠ dest) (empty : r temp = []) :
    Exec (duplicate i temp dest) r (6*(r i).length+2) (set r dest (r i++r dest)) := by
  let s := set (set r i []) temp ((r i).reverse++r temp)
  have hi : s temp = (r i).reverse := by simp [s,set,empty]
  have rr := reverse_spec r i temp it
  have back := mirror_loop temp i dest (Ne.symm it) td id s
  rw [hi,List.length_reverse,List.reverse_reverse] at back
  have eq : set (set (set s temp []) i (r i++s i)) dest (r i++s dest) = set r dest (r i++r dest) := by
    funext k
    by_cases kd : k = dest
    · subst k; simp [s,set,Function.update_of_ne,Ne.symm td,Ne.symm id]
    by_cases ki : k = i
    · subst k; simp [s,set,Function.update_of_ne,it,id]
    by_cases kt : k = temp
    · subst k; simp [set,Function.update_of_ne,td,Ne.symm it,empty]
    · simp [s,set,Function.update_of_ne,kt,ki,kd]
  rw [eq] at back
  convert exe_append rr back using 1
  omega

theorem move_spec (r : Bank Word) (i temp dest : R) (it : i ≠ temp) (id : i ≠ dest)
    (td : temp ≠ dest) (empty : r temp = []) :
    Exec (move i temp dest) r (6*(r i).length+2) (set (set r i []) dest (r i++r dest)) := by
  let s := set (set r i []) temp ((r i).reverse++r temp)
  have hi : s temp = (r i).reverse := by simp [s,set,empty]
  have rr := reverse_spec r i temp it
  have back := reverse_spec s temp dest td
  rw [hi,List.length_reverse,List.reverse_reverse] at back
  have eq : set (set s temp []) dest (r i++s dest) = set (set r i []) dest (r i++r dest) := by
    funext k
    by_cases kd : k = dest
    · subst k; simp [s,set,Function.update_of_ne,Ne.symm td,Ne.symm id]
    by_cases kt : k = temp
    · subst k; simp [set,Function.update_of_ne,td,Ne.symm it,empty]
    · simp [s,set,Function.update_of_ne,kt,kd]
  rw [eq] at back
  convert exe_append rr back using 1
  omega

#print axioms duplicate_spec
#print axioms move_spec
end WidthPaper.ReadTwo.Complete.StackBlocks
