import BodyMachine

namespace WidthPaper.ReadTwo.Complete.BodyMachine

set_option autoImplicit false
set_option maxHeartbeats 3000000

def extendHeader {α : Type} (r : Fin 8 → α) (a b : α) : Bank α :=
  ![r 0,r 1,r 2,r 3,r 4,r 5,r 6,r 7,a,b]
def extendCount {α : Type} (r : Fin 5 → α) (n k a : α) (spare : α) : Bank α :=
  ![r 0,r 1,r 3,r 4,spare,n,k,r 2,spare,a]
def extendArity {α : Type} (r : Fin 5 → α) (n k c a z : α) : Bank α :=
  ![r 0,r 1,r 2,r 3,r 4,n,k,c,z,a]
def extendLiteral {α : Type} (r : Fin 7 → α) (k c a : α) : Bank α :=
  ![r 0,r 1,r 2,r 3,r 4,r 5,k,c,r 6,a]

private theorem invoke_step {m : Machine} {bound : m.states ≤ 64} {phase : Fin 7}
    {layout : Layout m} {q s : Fin m.states} {top : Bank (Option Bool)} {op}
    (onExit : Option (Label × Bank StackOp))
    (h : m.action q (fun k => top (layout.port k)) = some (s,op)) :
    invoke m bound phase layout q.val top onExit = some (child bound phase s,layout.writes op) := by
  simp only [invoke,dif_pos q.isLt]
  rw [h]

private theorem embed {m : Machine} (bound : m.states ≤ 64) (phase : Fin 7)
    (layout : Layout m) (extend : (Fin (m.work+2) → Word) → Bank Word)
    (reads : ∀ r i, extend r (layout.port i) = r i)
    (writes : ∀ (r : Fin (m.work+2) → Word) (op : Fin (m.work+2) → StackOp),
      (fun k => (layout.writes op k).apply (extend r k)) =
        extend (fun k => (op k).apply (r k)))
    (dispatch : ∀ (q : Fin m.states) (top : Bank (Option Bool)), ∃ onExit,
      machine.action (child bound phase q) top = invoke m bound phase layout q.val top onExit)
    {f g : Frame m} {t : Nat} (run : StackSteps m f t g) :
    StackSteps machine (cfg (child bound phase f.state) (extend f.stack)) t
      (cfg (child bound phase g.state) (extend g.stack)) := by
  induction run with
  | nil => exact .nil _
  | @cons f q op g t h _ ih =>
    let top : Bank (Option Bool) := fun k => (extend f.stack k).head?
    obtain ⟨onExit,he⟩ := dispatch f.state top
    have action : m.action f.state (fun k => top (layout.port k)) = some (q,op) := by
      simpa only [top,reads] using h
    apply StackSteps.cons (he.trans (invoke_step onExit action))
    change StackSteps machine (cfg (child bound phase q) (fun k =>
      (layout.writes op k).apply (extend f.stack k))) t _
    rw [writes]
    exact ih

theorem header_steps  {f g : Frame Field.headerMachine} {t : Nat}
    (run : StackSteps Field.headerMachine f t g) :
    StackSteps machine (cfg (child (by decide) 0 f.state) (extendHeader f.stack [] [])) t
      (cfg (child (by decide) 0 g.state) (extendHeader g.stack [] [])) := by
  apply embed (by decide) 0 prefixLayout (fun r => extendHeader r [] []) _ _ _ run
  · intro r i
    fin_cases i <;> rfl
  · intro r op
    funext i
    fin_cases i <;> rfl
  · intro q top
    have hq : q.val < 26 := q.isLt
    have h : q.val < 64 := by omega
    simp [machine,child,addr,h,Nat.mod_eq_of_lt h]

theorem count_steps (n k a : Word) {f g : Frame ClauseCount.machine} {t : Nat}
    (run : StackSteps ClauseCount.machine f t g) :
    StackSteps machine (cfg (child (by decide) 1 f.state) (extendCount f.stack n k a [])) t
      (cfg (child (by decide) 1 g.state) (extendCount g.stack n k a [])) := by
  apply embed (by decide) 1 countLayout (fun r => extendCount r n k a []) _ _ _ run
  · intro r i
    fin_cases i <;> rfl
  · intro r op
    funext i
    fin_cases i <;> rfl
  · intro q top
    have hq : q.val < 6 := q.isLt
    have d : (64*1+q.val)/64 = 1 := by omega
    have rem : (64*1+q.val)%64 = q.val := by omega
    simp only [machine,child,addr]
    simp [d,rem]

theorem arity_steps (n k c a : Word) {f g : Frame ClauseArity.machine} {t : Nat}
    (run : StackSteps ClauseArity.machine f t g) :
    StackSteps machine (cfg (child (by decide) 2 f.state) (extendArity f.stack n k c a [])) t
      (cfg (child (by decide) 2 g.state) (extendArity g.stack n k c a [])) := by
  apply embed (by decide) 2 arityLayout (fun r => extendArity r n k c a []) _ _ _ run
  · intro r i
    fin_cases i <;> rfl
  · intro r op
    funext i
    fin_cases i <;> rfl
  · intro q top
    have hq : q.val < 16 := q.isLt
    have d : (64*2+q.val)/64 = 2 := by omega
    have rem : (64*2+q.val)%64 = q.val := by omega
    simp only [machine,child,addr]
    simp [d,rem]

theorem literalLast_steps (k c a : Word) {f g : Frame LiteralRead.machine} {t : Nat}
    (run : StackSteps LiteralRead.machine f t g) :
    StackSteps machine (cfg (child (by decide) 3 f.state) (extendLiteral f.stack k c a)) t
      (cfg (child (by decide) 3 g.state) (extendLiteral g.stack k c a)) := by
  apply embed (by decide) 3 literalLayout (fun r => extendLiteral r k c a) _ _ _ run
  · intro r i
    fin_cases i <;> rfl
  · intro r op
    funext i
    fin_cases i <;> rfl
  · intro q top
    have hq : q.val < 16 := q.isLt
    have d : (64*3+q.val)/64 = 3 := by omega
    have rem : (64*3+q.val)%64 = q.val := by omega
    simp only [machine,child,addr]
    simp [d,rem]

theorem literalFirst_steps (k c a : Word) {f g : Frame LiteralRead.machine} {t : Nat}
    (run : StackSteps LiteralRead.machine f t g) :
    StackSteps machine (cfg (child (by decide) 4 f.state) (extendLiteral f.stack k c a)) t
      (cfg (child (by decide) 4 g.state) (extendLiteral g.stack k c a)) := by
  apply embed (by decide) 4 literalLayout (fun r => extendLiteral r k c a) _ _ _ run
  · intro r i
    fin_cases i <;> rfl
  · intro r op
    funext i
    fin_cases i <;> rfl
  · intro q top
    have hq : q.val < 16 := q.isLt
    have d : (64*4+q.val)/64 = 4 := by omega
    have rem : (64*4+q.val)%64 = q.val := by omega
    simp only [machine,child,addr]
    simp [d,rem]

#print axioms header_steps
#print axioms count_steps
#print axioms arity_steps
#print axioms literalLast_steps
#print axioms literalFirst_steps
end WidthPaper.ReadTwo.Complete.BodyMachine
