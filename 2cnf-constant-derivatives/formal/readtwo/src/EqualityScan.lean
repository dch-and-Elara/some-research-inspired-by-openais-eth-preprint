import PhysicalScheduler
import RegisterCopy

namespace WidthPaper.ReadTwo.Complete.PhysicalScheduler
open StackBlocks
set_option autoImplicit false
set_option maxHeartbeats 2000000

theorem erase_spec (r : Bank Word) (i : R) :
    Exec (erase i) r (3*(r i).length+1) (StackBlocks.set r i []) := by
  generalize h : r i = xs
  induction xs generalizing r with
  | nil =>
    have eq : StackBlocks.set r i [] = r := by rw [← h]; exact Function.update_eq_self .. 
    rw [eq]
    exact exe_stop _ _ _ (by simp [occupied,tops,h])
  | cons b bs ih =>
    let s := StackBlocks.set r i bs
    have hh : s i = bs := Function.update_self ..
    have single : Exec (pop i) r 1 s := by simpa [s,h] using pop_spec r i
    have rr := exe_again (occupied i) (pop i) (by simp [occupied,tops,h]) single (ih s hh)
    have eq : StackBlocks.set s i [] = StackBlocks.set r i [] := Function.update_idem ..
    rw [eq] at rr
    convert rr using 1
    simp; omega

private def compareBody := fixed [(query,.pop),(other,.pop)]
private def pairState (r : Bank Word) (x y : Word) :=
  StackBlocks.set (StackBlocks.set r query x) other y
private def matching : Test := fun t => (t query).isSome && t query == t other

private theorem compare_loop (r : Bank Word) (x y : Word) :
    ∃ u ≤ 3*x.length+1, ∃ a b : Word, a.length ≤ x.length ∧ b.length ≤ y.length ∧
      (a = [] ∧ b = [] ↔ x = y) ∧
      Exec (loop matching compareBody) (pairState r x y) u (pairState r a b) := by
  induction x generalizing y with
  | nil =>
    exact ⟨1,by decide,[],y,by rfl,by rfl,by simp [eq_comm],exe_stop _ _ _ rfl⟩
  | cons h xs ih =>
    cases y with
    | nil =>
      exact ⟨1,by omega,h::xs,[],by rfl,by rfl,by simp,exe_stop _ _ _ rfl⟩
    | cons g ys =>
      by_cases he : h = g
      · subst g
        obtain ⟨u,hu,a,b,ha,hb,valid,run⟩ := ih ys
        have single : Exec compareBody (pairState r (h::xs) (h::ys)) 1 (pairState r xs ys) := by
          have t := exe_atom (fun _ => writes [(query,.pop),(other,.pop)]) (pairState r (h::xs) (h::ys))
          convert t using 2
          funext k
          fin_cases k <;> rfl
        refine ⟨1+1+1+u,by simp; omega,a,b,by simp; omega,by simp; omega,?_,?_⟩
        · simpa using valid
        · exact exe_again _ _ (by cases h <;> rfl) single run
      · have test : matching (tops (pairState r (h::xs) (g::ys))) = false := by
          change (true && ((some h : Option Bool) == some g)) = false
          simp [he]
        exact ⟨1,by omega,h::xs,g::ys,by rfl,by rfl,by simp [he],exe_stop _ _ _ test⟩

/-- The comparator checks equality of the entire identifier, distinguishing
a proper prefix as well as a mismatch. It preserves all source registers. -/
theorem equal_keys (r : Bank Word) (a b flag : R)
    (atmp : a ≠ tmp) (aq : a ≠ query) (bt : b ≠ tmp) (bo : b ≠ other)
    (bq : b ≠ query) (fq : flag ≠ query) (fo : flag ≠ other)
    (t0 : r tmp = []) (q0 : r query = []) (o0 : r other = []) :
    ∃ t ≤ 16*((r a).length+(r b).length+1),
      Exec (equalKeys a b flag) r t (StackBlocks.set r flag ((r a == r b)::r flag)) := by
  let x := r a
  let y := r b
  let s := StackBlocks.set r query x
  have ta : Exec (duplicate a tmp query) r (6*x.length+2) s := by
    simpa [x,s,q0] using duplicate_spec r a tmp query atmp aq (by decide) t0
  have sb : s b = y := Function.update_of_ne bq ..
  have so : s other = [] := by simpa [s,StackBlocks.set,query,other,Function.update_of_ne] using o0
  have st : s tmp = [] := by simpa [s,StackBlocks.set,query,tmp,Function.update_of_ne] using t0
  have tb : Exec (duplicate b tmp other) s (6*y.length+2) (pairState r x y) := by
    simpa only [sb,so,List.append_nil] using duplicate_spec s b tmp other bt bo (by decide) st
  obtain ⟨u,hu,i,j,hi,hj,good,scan⟩ := compare_loop r x y
  let val := (x == y)
  let p := pairState r i j
  let f := StackBlocks.set p flag (val::r flag)
  have bit : (i.head?.isNone && j.head?.isNone) = val := by
    apply Bool.eq_iff_iff.mpr
    simpa [val] using good
  have stamp : Exec (atom (fun t => writes [(flag,.push ((t query).isNone && (t other).isNone))])) p 1 f := by
    have e := exe_atom (fun t => writes [(flag,.push ((t query).isNone && (t other).isNone))]) p
    convert e using 2
    funext k
    by_cases h : k = flag
    · subst k
      simp [f,applyOps,StackBlocks.set,writes,StackOp.apply,tops,p,pairState,Function.update_of_ne,
        query,other] at *
      first | rfl | simp_all
    · simp [f,StackBlocks.set,applyOps,writes,StackOp.apply,Function.update_of_ne,h,Ne.symm h]
  have qo : query ≠ other := by decide
  have qi : f query = i := by simp [f,p,pairState,StackBlocks.set,Ne.symm fq,qo,Function.update_of_ne]
  have oj : (StackBlocks.set f query []) other = j := by simp [f,p,pairState,StackBlocks.set,Ne.symm fo,Ne.symm qo,Function.update_of_ne]
  have z := erase_spec f query
  rw [qi] at z
  have z' := erase_spec (StackBlocks.set f query []) other
  rw [oj] at z'
  have frame : StackBlocks.set (StackBlocks.set f query []) other [] = StackBlocks.set r flag (val::r flag) := by
    funext k
    by_cases h : k = query
    · subst k; simp [StackBlocks.set,Function.update_of_ne,Ne.symm fq,qo,q0]
    by_cases h' : k = other
    · subst k; simp [StackBlocks.set,Function.update_of_ne,Ne.symm fo,o0]
    · by_cases kf : k = flag <;> simp [f,p,pairState,StackBlocks.set,Function.update_apply,h,h',kf,fq,fo]
  rw [frame] at z'
  refine ⟨_,?_,exe_append (exe_append (exe_append (exe_append (exe_append ta tb) scan) stamp) z) z'⟩
  change _ ≤ 16*(x.length+y.length+1)
  omega

#print axioms equal_keys
end WidthPaper.ReadTwo.Complete.PhysicalScheduler
