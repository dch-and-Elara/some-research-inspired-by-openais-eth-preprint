import PhysicalScheduler
import RegisterMove
namespace WidthPaper.ReadTwo.Complete.PhysicalScheduler
open StackBlocks
open BodyMachine (signedField signedClause)
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000

private def fieldState (r : Bank Word) (w temp : Word) :=
  StackBlocks.set (StackBlocks.set r selected w) tmp temp

theorem read_field (r : Bank Word) (id : R) (it : id ≠ tmp) (is' : id ≠ selected)
    (ds tail : Word) (wire : r selected = StackLookup.field ds++tail) (temp : r tmp = []) :
    Exec (readField selected id) r (7*ds.length+3)
      (StackBlocks.set (StackBlocks.set r selected tail) id (ds++r id)) := by
  let body := pop selected ++ moveTop selected tmp
  have digits (w acc : Word) : Exec (loop (one selected) body)
      (fieldState r (StackLookup.field w++tail) acc) (4*w.length+1) (fieldState r (false::tail) (w.reverse++acc)) := by
    induction w generalizing acc with
    | nil => exact exe_stop _ _ _ rfl
    | cons b w ih =>
      let s := fieldState r (true::b::(StackLookup.field w++tail)) acc
      let p := StackBlocks.set s selected (b::(StackLookup.field w++tail))
      have h : Exec (pop selected) s 1 p := pop_spec s selected
      have h' := moveTop_spec p selected tmp (by decide) b (StackLookup.field w++tail) rfl
      have eq : StackBlocks.set (StackBlocks.set p selected (StackLookup.field w++tail)) tmp (b::p tmp) =
          fieldState r (StackLookup.field w++tail) (b::acc) := by funext j; fin_cases j <;> rfl
      rw [eq] at h'
      have path := exe_again (one selected) body (r := s) rfl (exe_append h h') (ih (b::acc))
      simpa [s,StackLookup.field,List.reverse_cons,List.append_assoc,Nat.mul_add,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using path
  have first := digits ds []
  have start : fieldState r (StackLookup.field ds++tail) [] = r := by
    rw [← wire,← temp]
    simp [fieldState,StackBlocks.set,Function.update_eq_self]
  rw [start,List.append_nil] at first
  let s := fieldState r (false::tail) ds.reverse
  let p := StackBlocks.set s selected tail
  have oneStep : Exec (pop selected) s 1 p := pop_spec s selected
  have last := reverse_spec p tmp id (Ne.symm it)
  have ptmp : p tmp = ds.reverse := rfl
  have pi : p id = r id := by simp [p,s,fieldState,StackBlocks.set,is',it,Function.update_of_ne]
  rw [ptmp,pi,List.reverse_reverse,List.length_reverse] at last
  have eq : StackBlocks.set (StackBlocks.set p tmp []) id (ds++r id) =
      StackBlocks.set (StackBlocks.set r selected tail) id (ds++r id) := by
    funext j
    by_cases ji : j = id
    · subst j; simp [StackBlocks.set]
    by_cases jt : j = tmp
    · subst j; simp [StackBlocks.set,ji,Function.update_of_ne,show tmp ≠ selected by decide,temp]
    by_cases js : j = selected
    · subst j; simp [p,StackBlocks.set,ji,Function.update_of_ne,jt]
    · simp [p,s,fieldState,StackBlocks.set,ji,js,jt,Function.update_of_ne]
  rw [eq] at last
  have h := exe_append (exe_append first oneStep) last
  convert h using 1
  omega

theorem read_signed (r : Bank Word) (id sg : R) (it : id ≠ tmp) (is' : id ≠ selected)
    (sgs : sg ≠ selected) (sgt : sg ≠ tmp) (ids : id ≠ sg)
    (lit : NumLiteral) (tail : Word) (wire : r selected = signedField lit++tail) (t0 : r tmp = []) :
    Exec (readLiteral id sg) r (7*lit.2.length+7)
      (StackBlocks.set (StackBlocks.set (StackBlocks.set r selected tail) sg (lit.1::r sg)) id (lit.2++r id)) := by
  let body := StackLookup.field lit.2++tail
  let p := StackBlocks.set r selected (lit.1::body)
  let s := StackBlocks.set (StackBlocks.set p selected body) sg (lit.1::r sg)
  have first := pop_spec r selected
  change r selected = true::lit.1::body at wire
  rw [wire,List.tail_cons] at first
  have oneStep := moveTop_spec p selected sg (Ne.symm sgs) lit.1 body (Function.update_self ..)
  have ps : p sg = r sg := Function.update_of_ne sgs ..
  rw [ps] at oneStep
  have sw : s selected = body := by simp [s,StackBlocks.set,Ne.symm sgs,Function.update_of_ne]
  have st : s tmp = [] := by simpa [s,p,StackBlocks.set,Ne.symm sgt,show tmp ≠ selected by decide,Function.update_of_ne] using t0
  have third := read_field s id it is' lit.2 tail sw st
  have ri : s id = r id := by simp [s,p,StackBlocks.set,ids,is',Function.update_of_ne]
  rw [ri] at third
  have eq : StackBlocks.set (StackBlocks.set s selected tail) id (lit.2++r id) =
      StackBlocks.set (StackBlocks.set (StackBlocks.set r selected tail) sg (lit.1::r sg)) id (lit.2++r id) := by
    funext j
    by_cases ji : j = id
    · subst j; simp [StackBlocks.set]
    by_cases js : j = selected
    · subst j; simp [s,p,StackBlocks.set,Ne.symm sgs,ji,Function.update_of_ne]
    by_cases ju : j = sg
    · subst j; simp [s,p,StackBlocks.set,sgs,ji,Function.update_of_ne]
    · simp [s,p,StackBlocks.set,ji,js,ju,Function.update_of_ne]
  rw [eq] at third
  have test : one selected (tops r) = true := by simp [one,tops,wire]
  have run := exe_yes _ _ [] test (exe_append (exe_append first oneStep) third)
  convert run using 1
  omega

#print axioms read_signed
end WidthPaper.ReadTwo.Complete.PhysicalScheduler
