import BlockProof

namespace WidthPaper.ReadTwo.Complete.StackBlocks
set_option autoImplicit false
set_option maxHeartbeats 1800000

def portOf {n : Nat} (ports : Fin n → R) (j : R) :=
  (List.finRange n).find? fun k => ports k == j

def mounted {n : Nat} (ports : Fin n → R) (outside : Bank Word) (inside : Fin n → Word) : Bank Word :=
  fun j => ((portOf ports j).map inside).getD (outside j)

private def mapped {n : Nat} (ports : Fin n → R) (ops : Fin n → StackOp) : Ops :=
  fun j => ((portOf ports j).map ops).getD .keep

private theorem writesMounted {n : Nat} (ports : Fin n → R) (o : Bank Word) (r : Fin n → Word)
    (ops : Fin n → StackOp) :
    applyOps (mapped ports ops) (mounted ports o r) = mounted ports o (fun i => (ops i).apply (r i)) := by
  funext j
  cases h : portOf ports j <;> simp [applyOps,mapped,mounted,h,StackOp.apply]

private theorem invoke_size (m : Machine) (p : Fin (m.work+2) → R) (exitOp : Fin m.states → Ops) :
    (invoke m p exitOp).length = m.states+1 := by simp [invoke]

theorem exe_invoke (m : Machine) (p : Fin (m.work+2) → R) (o : Bank Word) (exitOp : Fin m.states → Ops)
    (wiring : ∀ i, portOf p (p i) = some i)
    (r : Fin (m.work+2) → Word) {g : Frame m} {t : Nat}
    (h : StackSteps m ⟨m.start,r⟩ t g)
    (halt : m.action g.state (fun i => (g.stack i).head?) = none) :
    Exec (invoke m p exitOp) (mounted p o r) (1+t+1)
      (applyOps (exitOp g.state) (mounted p o g.stack)) := by
  intro big base sl
  let c := invoke m p exitOp
  have len : c.length = m.states+1 := invoke_size m p exitOp
  have endBound : base+c.length ≤ big.length := sl.bound
  have read (regs : Fin (m.work+2) → Word) :
      (fun k => tops (mounted p o regs) (p k)) = (fun k => (regs k).head?) := by
    funext k
    simp [tops,mounted,wiring]
  have atState (q : Fin m.states) :
      c[1+q.val]'(by omega) = (fun pc t =>
        match m.action q (fun k => t (p k)) with
        | none => (pc-q.val+m.states,exitOp q)
        | some (s,ops) => (pc-q.val+s.val,mapped p ops)) := by
    simp [c,invoke,Nat.add_comm 1]
    rfl
  have trace {f g : Frame m} {u : Nat} (st : StackSteps m f u g) :
      Path big (base+(1+f.state.val)) (mounted p o f.stack) u (base+(1+g.state.val)) (mounted p o g.stack) := by
    induction st with
    | nil => exact .done _ _
    | @cons f s ops g u next _ ih =>
      have hold := sl.atPC ⟨1+f.state.val,by change 1+_ < c.length; omega⟩
      change big[base+(1+f.state.val)]? = some c[1+f.state.val] at hold
      rw [atState] at hold
      have w := writesMounted p o f.stack ops
      exact Path.step hold (by simp [read,next]; omega) (by have := s.isLt; omega)
        (w.symm ▸ ih)
  let mid := trace h
  have entry : Path big base (mounted p o r) 1 (base+(1+m.start.val)) (mounted p o r) := by
    have hold := sl.atPC ⟨0,by change 0 < c.length; omega⟩
    exact Path.step (next := base+(1+m.start.val)) (ops := keeps) hold (by simp [invoke,Nat.add_assoc]) (by have := m.start.isLt; omega) (.done _ _)
  have e := sl.atPC ⟨1+g.state.val,by change 1+_ < c.length; omega⟩
  change big[base+(1+g.state.val)]? = some c[1+g.state.val] at e
  rw [atState] at e
  have last : Path big (base+(1+g.state.val)) (mounted p o g.stack) 1 (base+c.length)
      (applyOps (exitOp g.state) (mounted p o g.stack)) :=
    Path.step e (by simp [read,halt,len]; omega) endBound (.done _ _)
  exact (entry.join mid).join last

#print axioms exe_invoke
end WidthPaper.ReadTwo.Complete.StackBlocks
