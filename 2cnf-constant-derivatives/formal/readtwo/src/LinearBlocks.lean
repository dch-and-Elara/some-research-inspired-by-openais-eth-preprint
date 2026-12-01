import LiteralClassify
namespace WidthPaper.ReadTwo.Complete.PhysicalScheduler
open StackBlocks
set_option autoImplicit false
set_option maxHeartbeats 3000000

def Bounded (r : Bank Word) (m : Nat) := ∀ j, (r j).length ≤ m

private theorem path_height {c : Code} {q s t : Nat} {r f : Bank Word} (h : StackBlocks.Path c q r t s f)
    (j : R) : (f j).length ≤ (r j).length+t := by
  induction h with
  | done => simp
  | @step pc rs next ops t last final ins _ _ _ _ ih =>
    have grow : ((ops j).apply (rs j)).length ≤ (rs j).length+1 := by
      cases ops j <;> cases rs j <;> simp [StackOp.apply]
      omega
    change (final j).length ≤ ((ops j).apply (rs j)).length+t at ih
    omega

structure LinearBlock where
  code : Code
  eval : Bank Word → Bank Word
  factor : Nat
  runs : ∀ (r : Bank Word) (m : Nat), r tmp = [] → Bounded r m →
    ∃ t ≤ factor*(m+1), Exec code r t (eval r) ∧ eval r tmp = []

namespace LinearBlock
def nop : LinearBlock where
  code := []
  eval r := r
  factor := 0
  runs r _ clean _ := ⟨0,by omega,exe_nil r,clean⟩

def seq (a b : LinearBlock) : LinearBlock where
  code := a.code++b.code
  eval r := b.eval (a.eval r)
  factor := a.factor+b.factor*(a.factor+1)
  runs := by
    intro r m clean bd
    obtain ⟨u,hu,h,clean'⟩ := a.runs r m clean bd
    have hbd : Bounded (a.eval r) (m+u) := fun j =>
      (path_height (h (root_slice a.code)) j).trans (Nat.add_le_add_right (bd j) _)
    obtain ⟨v,hv,k,clean''⟩ := b.runs (a.eval r) (m+u) clean' hbd
    have cap : m+u+1 ≤ (a.factor+1)*(m+1) := by rw [Nat.add_mul,Nat.one_mul]; omega
    refine ⟨u+v,?_,exe_append h k,clean''⟩
    rw [Nat.add_mul,Nat.mul_assoc]
    exact Nat.add_le_add hu (hv.trans (Nat.mul_le_mul_left _ cap))

infixl:55 " >>> " => seq

def cond (p : Test) (a b : LinearBlock) : LinearBlock where
  code := branch p a.code b.code
  eval r := if p (tops r) then a.eval r else b.eval r
  factor := max a.factor b.factor + 2
  runs := by
    intro r m clean bd
    cases h : p (tops r) with
    | true =>
      obtain ⟨u,hu,act,tmp0⟩ := a.runs r m clean bd
      simp only [if_true]
      have cap := hu.trans (Nat.mul_le_mul_right (m+1) (Nat.le_max_left a.factor b.factor))
      exact ⟨1+u+1,by rw [Nat.add_mul]; omega,exe_yes _ _ _ h act,tmp0⟩
    | false =>
      obtain ⟨u,hu,act,tmp0⟩ := b.runs r m clean bd
      simp only [Bool.false_eq_true,if_false]
      have cap := hu.trans (Nat.mul_le_mul_right (m+1) (Nat.le_max_right a.factor b.factor))
      exact ⟨1+u,by rw [Nat.add_mul]; omega,exe_no _ _ _ h act,tmp0⟩

def writeEvent (n : Nat) : LinearBlock where
  code := emitSmall n
  eval r := StackBlocks.set r events ((false::List.replicate n true)++r events)
  factor := n+1
  runs r m clean _ := ⟨n+1,by nlinarith,small_code n r,clean⟩

def writeTable : LinearBlock where
  code := emitTable
  eval r := StackBlocks.set r events ((codeWord (eventNumber (.clause (frameTable r)))).reverse++r events)
  factor := 278
  runs r m clean _ := by
    obtain ⟨t,ht,h⟩ := table_code r
    exact ⟨t,by omega,h,clean⟩

def copyReg (a b : R) (at' : a ≠ tmp) (bt : b ≠ tmp) (ab : a ≠ b) : LinearBlock where
  code := duplicate a tmp b
  eval r := StackBlocks.set r b (r a++r b)
  factor := 8
  runs r m clean bd :=
    ⟨_,by have := bd a; omega,duplicate_spec r _ _ _ at' ab (Ne.symm bt) clean,
      by simpa [StackBlocks.set,Function.update_of_ne,Ne.symm bt] using clean⟩

def moveReg (a b : R) (at' : a ≠ tmp) (bt : b ≠ tmp) (ab : a ≠ b) : LinearBlock where
  code := move a tmp b
  eval r := StackBlocks.set (StackBlocks.set r a []) b (r a++r b)
  factor := 8
  runs r m clean bd :=
    ⟨_,by have := bd a; omega,move_spec r _ _ _ at' ab (Ne.symm bt) clean,
      by simpa [StackBlocks.set,Function.update_of_ne,Ne.symm bt,Ne.symm at'] using clean⟩

def wipe (a : R) (at' : a ≠ tmp) : LinearBlock where
  code := erase a
  eval r := StackBlocks.set r a []
  factor := 4
  runs r m clean bd :=
    ⟨_,by have := bd a; omega,erase_spec r _,
      by simpa [StackBlocks.set,Function.update_of_ne,Ne.symm at'] using clean⟩

def action (op : Top → Ops) (ok : ∀ t, op t tmp = .keep) : LinearBlock where
  code := atom op
  eval r := applyOps (op (tops r)) r
  factor := 1
  runs r m clean _ := ⟨1,by omega,exe_atom _ _,by simp [applyOps,ok,StackOp.apply,clean]⟩

end LinearBlock
#print axioms LinearBlock.seq
end WidthPaper.ReadTwo.Complete.PhysicalScheduler
