import PhysicalScheduler
import RegisterCopy

namespace WidthPaper.ReadTwo.Complete.PhysicalScheduler
open StackBlocks
open StackBinaryCounter (value subtractOne)
set_option autoImplicit false
set_option maxHeartbeats 1800000

private theorem split_positive (w : Word) (pos : 0 < value w) :
    ∃ m tail, w = List.replicate m false ++ true::tail := by
  induction w with
  | nil => contradiction
  | cons b w ih =>
    cases b with
    | true => exact ⟨0,w,rfl⟩
    | false =>
      have h : 0 < value w := by simpa [value,bitNat] using pos
      obtain ⟨m,bs,rfl⟩ := ih h
      exact ⟨m+1,bs,by simp [List.replicate_succ]⟩

private def borrowState (r : Bank Word) (ds temp : Word) :=
  StackBlocks.set (StackBlocks.set r varCount ds) tmp temp

private def isZeroBit : Test := fun t => t varCount == some false
private def borrowOne := fixed [(varCount,.pop),(tmp,.push true)]

private theorem borrow_prefix (r : Bank Word) (n : Nat) (tail temp : Word) :
    Exec (loop isZeroBit borrowOne) (borrowState r (List.replicate n false++true::tail) temp)
      (3*n+1) (borrowState r (true::tail) (List.replicate n true++temp)) := by
  induction n generalizing temp with
  | zero => exact exe_stop _ _ _ rfl
  | succ m ih =>
    let ds := List.replicate m false ++ true::tail
    have step : Exec borrowOne (borrowState r (false::ds) temp) 1 (borrowState r ds (true::temp)) := by
      have h := exe_atom (fun _ => writes [(varCount,.pop),(tmp,.push true)]) (borrowState r (false::ds) temp)
      convert h using 2
      funext j
      fin_cases j <;> rfl
    have h := exe_again isZeroBit borrowOne (r := borrowState r (false::ds) temp) rfl step (ih (true::temp))
    have eq : List.replicate (m+1) true++temp = List.replicate m true++true::temp := by
      rw [List.replicate_add,List.append_assoc]; rfl
    rw [eq,List.replicate_succ]
    convert h using 1
    omega

theorem decrement_spec (r : Bank Word) (empty : r tmp = []) (pos : 0 < value (r varCount)) :
    ∃ t ≤ 6*(r varCount).length+4, Exec decrement r t
      (StackBlocks.set r varCount (subtractOne (r varCount)).2) := by
  obtain ⟨m,tail,eq⟩ := split_positive (r varCount) pos
  let ones := List.replicate m true
  have start : borrowState r (List.replicate m false++true::tail) [] = r := by
    rw [← eq,← empty]
    simp [borrowState,StackBlocks.set,Function.update_eq_self]
  have h := borrow_prefix r m tail []
  rw [start,List.append_nil] at h
  let s := borrowState r (true::tail) ones
  have trueBit : s varCount = true::tail := rfl
  let a := StackBlocks.set s varCount tail
  have popBit : Exec (pop varCount) s 1 a := by simpa only [trueBit,List.tail_cons] using pop_spec s varCount
  have ha : a varCount = tail := rfl
  let b := StackBlocks.set a varCount (false::tail)
  have pushBit : Exec (push varCount false) a 1 b := by simpa only [ha] using push_spec a varCount false
  have bt : b tmp = ones := rfl
  have bv : b varCount = false::tail := rfl
  have finish := reverse_spec b tmp varCount (by decide)
  rw [bt,bv] at finish
  have sub (n : Nat) : subtractOne (List.replicate n false++true::tail) =
      (false,List.replicate n true++false::tail) := by
    induction n with
    | zero => rfl
    | succ n ih => simp [List.replicate_succ,subtractOne,ih]
  have final : StackBlocks.set (StackBlocks.set b tmp []) varCount (ones.reverse++false::tail) =
      StackBlocks.set r varCount (subtractOne (r varCount)).2 := by
    rw [eq,sub]
    funext j
    by_cases hv : j = varCount
    · subst j; simp [StackBlocks.set,ones]
    by_cases ht : j = tmp
    · subst j; simp [StackBlocks.set,Function.update_of_ne,hv,empty]
    · simp [b,a,s,borrowState,StackBlocks.set,Function.update_of_ne,hv,ht]
  rw [final] at finish
  refine ⟨_,?_,exe_append (exe_append (exe_append h popBit) pushBit) finish⟩
  simp [eq,ones]
  omega

#print axioms decrement_spec
end WidthPaper.ReadTwo.Complete.PhysicalScheduler
