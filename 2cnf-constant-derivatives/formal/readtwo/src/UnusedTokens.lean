import BinaryBorrow

namespace WidthPaper.ReadTwo.Complete.PhysicalScheduler
open StackBlocks
open StackBinaryCounter (value subtractOne subtractOne_value)
set_option autoImplicit false
set_option maxHeartbeats 2500000

private def remState (r : Bank Word) (w : Word) (k : Nat) :=
  StackBlocks.set (StackBlocks.set r varCount w) tokens (List.replicate k true)

private def consume := loop (occupied tokens) (pop tokens ++ decrement)

private theorem consume_all (r : Bank Word) (tmp0 : r tmp = []) (k : Nat) (w : Word) (enough : k ≤ value w) :
    ∃ t ≤ (6*w.length+7)*k+1, ∃ ds : Word, ds.length = w.length ∧ value ds+k = value w ∧
      Exec consume (remState r w k) t (remState r ds 0) := by
  induction k generalizing w with
  | zero => exact ⟨1,by omega,w,rfl,by omega,exe_stop _ _ _ rfl⟩
  | succ k ih =>
    have pos : 0 < value w := by omega
    let s := remState r w k
    have vw : s varCount = w := rfl
    have tmp0' : s tmp = [] := tmp0
    obtain ⟨u,hu,sub⟩ := decrement_spec s tmp0' (show 0 < value (s varCount) from pos)
    have next := subtractOne_value w
    obtain ⟨width,borrow,ar⟩ := next
    have under : (subtractOne w).1 = false := Bool.eq_false_iff.mpr (by intro h; have := borrow.mp h; omega)
    rw [under] at ar
    simp only [Bool.false_eq_true,if_false,Nat.add_zero] at ar
    obtain ⟨t,ht,ds,hd,ve,rest⟩ := ih (subtractOne w).2 (by omega)
    have popStep : Exec (pop tokens) (remState r w (k+1)) 1 s := by
      have h := pop_spec (remState r w (k+1)) tokens
      have eq : StackBlocks.set (remState r w (k+1)) tokens (List.replicate k true) = s := by
        simp [s,remState,StackBlocks.set,Function.update_idem]
      exact eq ▸ h
    have post : StackBlocks.set s varCount (subtractOne (s varCount)).2 = remState r (subtractOne w).2 k := by
      funext j
      fin_cases j <;> rfl
    rw [post] at sub
    have run := exe_again (occupied tokens) (pop tokens ++ decrement)
      (r := remState r w (k+1)) rfl (exe_append popStep sub) rest
    rw [width] at ht
    rw [vw] at hu
    refine ⟨1+(1+u)+1+t,?_,ds,hd.trans width,by omega,run⟩
    rw [Nat.mul_succ]
    omega

def dropZeros : Word → Word
  | false::w => dropZeros w
  | w => w

theorem dropZeros_pos (ds : Word) : (dropZeros ds).isEmpty = false ↔ 0 < value ds := by
  induction ds with
  | nil => decide
  | cons b bs ih => cases b <;> simp [dropZeros,value,bitNat,ih]

theorem trim_zeros (r : Bank Word) (j : R) :
    ∃ t ≤ 3*(r j).length+1, Exec (loop (fun v => v j == some false) (pop j)) r t
      (StackBlocks.set r j (dropZeros (r j))) := by
  generalize inword : r j = xs
  induction xs generalizing r with
  | nil =>
    have eq : StackBlocks.set r j (dropZeros []) = r := by change StackBlocks.set r j [] = r; rw [← inword]; exact Function.update_eq_self ..
    exact ⟨1,by decide,eq.symm ▸ exe_stop _ _ _ (by simp [tops,inword])⟩
  | cons b bs ih =>
    cases b with
    | true =>
      have eq : StackBlocks.set r j (dropZeros (true::bs)) = r := by change StackBlocks.set r j (true::bs) = r; rw [← inword]; exact Function.update_eq_self ..
      exact ⟨1,by omega,eq.symm ▸ exe_stop _ _ _ (by simp [tops,inword])⟩
    | false =>
      let s := StackBlocks.set r j bs
      have h := pop_spec r j
      rw [inword,List.tail_cons] at h
      obtain ⟨t,ht,run⟩ := ih s (Function.update_self ..)
      have e : StackBlocks.set s j (dropZeros bs) = StackBlocks.set r j (dropZeros bs) := Function.update_idem ..
      rw [e] at run
      exact ⟨1+1+1+t,by simp; omega,exe_again _ _ (by simp [tops,inword]) h run⟩

/-- Consume the actual unary distinct-count tokens against a fixed-width
binary variable count. Output records whether even one variable is unused. -/
theorem unused_result (r : Bank Word) (k : Nat) (ht : r tokens = true::List.replicate k true)
    (tmp0 : r tmp = []) (enough : k ≤ value (r varCount)) :
    ∃ t ≤ (6*(r varCount).length+7)*k + 3*(r varCount).length+4, ∃ ds : Word,
      Exec unusedCheck r t
        (StackBlocks.set (StackBlocks.set (StackBlocks.set r tokens []) varCount ds) unusedVar
          (decide (k < value (r varCount))::r unusedVar)) := by
  let w := r varCount
  have start := pop_spec r tokens
  rw [ht,List.tail_cons] at start
  have initial : remState r w k = StackBlocks.set r tokens (List.replicate k true) := by
    simp [remState,w,StackBlocks.set,Function.update_eq_self]
  obtain ⟨u,hu,ds,length,v,consumed⟩ := consume_all r tmp0 k w enough
  rw [initial] at consumed
  let s := remState r ds 0
  have sw : s varCount = ds := rfl
  obtain ⟨a,ha,trim⟩ := trim_zeros s varCount
  rw [sw] at trim ha
  let zs := StackBlocks.set s varCount (dropZeros ds)
  let flag := decide (k < value w)
  have zv : zs varCount = dropZeros ds := rfl
  have pos : (zs varCount).head?.isSome = flag := by
    apply Bool.eq_iff_iff.mpr
    simp only [zv,flag,decide_eq_true_eq]
    have hp := dropZeros_pos ds
    cases eq : dropZeros ds <;> simp [eq] at hp ⊢ <;> omega
  have stamp := exe_atom (fun top => writes [(unusedVar,.push (top varCount).isSome)]) zs
  have result : applyOps (writes [(unusedVar,.push (tops zs varCount).isSome)]) zs =
      StackBlocks.set (StackBlocks.set (StackBlocks.set r tokens []) varCount (dropZeros ds)) unusedVar
          (flag::r unusedVar) := by
    change (zs varCount).head?.isSome = flag at pos
    funext j
    fin_cases j <;> first | rfl | exact congrArg (fun b => b::r unusedVar) pos
  rw [result] at stamp
  refine ⟨_,?_,dropZeros ds,exe_append (exe_append (exe_append start consumed) trim) stamp⟩
  change _ ≤ (6*w.length+7)*k + 3*w.length+4
  omega

#print axioms unused_result
end WidthPaper.ReadTwo.Complete.PhysicalScheduler
