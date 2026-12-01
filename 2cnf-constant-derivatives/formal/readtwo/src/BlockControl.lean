import BlockProof

namespace WidthPaper.ReadTwo.Complete.StackBlocks
set_option autoImplicit false

private theorem jump {big c : Code} {base offset next : Nat} {regs : Bank Word} (sl : Slice big base c)
    (i : offset < c.length) (h : c[offset] (base+offset) (tops regs) = (next,keeps))
    (lim : next ≤ base+c.length) : Path big (base+offset) regs 1 next regs :=
  Path.step (sl.atPC ⟨offset,i⟩) h (lim.trans sl.bound) (.done _ _)

theorem exe_yes (p : Test) (a b : Code) {r s : Bank Word} {u : Nat}
    (test : p (tops r) = true) (yes : Exec a r u s) : Exec (branch p a b) r (1+u+1) s := by
  intro big base sl
  have len : (branch p a b).length = a.length+b.length+2 := by simp [branch]; omega
  have start := jump (regs := r) (offset := 0) (next := base+1) sl (by omega)
    (by simp [branch,test]) (by omega)
  let j : Instr := fun pc _ => (pc+b.length+1,keeps)
  have mid := sl.part [fun pc top => (if p top then pc+1 else pc+a.length+2,keeps)] a
    (j::b) (by simp [branch,j])
  have path : Path big (base+1) r u (base+1+a.length) s := yes mid
  have last := jump (regs := s) (offset := a.length+1) (next := base+(branch p a b).length) sl
    (by omega) (by
      simp [branch]
      omega) (by omega)
  rw [show base+(a.length+1) = base+1+a.length by omega] at last
  exact (start.join path).join last

theorem exe_no (p : Test) (a b : Code) {r s : Bank Word} {u : Nat}
    (test : p (tops r) = false) (no : Exec b r u s) : Exec (branch p a b) r (1+u) s := by
  intro big base sl
  have len : (branch p a b).length = a.length+b.length+2 := by simp [branch]; omega
  let head : Instr := fun pc top => (if p top then pc+1 else pc+a.length+2,keeps)
  let j : Instr := fun pc _ => (pc+b.length+1,keeps)
  let left := head::(a++[j])
  have start := jump (regs := r) (offset := 0) (next := base+left.length) sl (by omega)
    (by simp [branch,test,left]; omega) (by simp [left]; omega)
  have mid := sl.part left b [] (by simp [branch,head,left,j,List.append_assoc])
  convert start.join (no mid) using 1
  simp [len,left]
  omega

theorem exe_stop (p : Test) (body : Code) (r : Bank Word) (test : p (tops r) = false) :
    Exec (loop p body) r 1 r := by
  intro big base sl
  have len : (loop p body).length = body.length+2 := by simp [loop]
  exact jump (offset := 0) sl (by omega) (by simp [loop,test]; omega) (by omega)

theorem exe_again (p : Test) (body : Code) {r s f : Bank Word} {u v : Nat}
    (test : p (tops r) = true) (h : Exec body r u s) (rest : Exec (loop p body) s v f) :
    Exec (loop p body) r (1+u+1+v) f := by
  intro big base sl
  have len : (loop p body).length = body.length+2 := by simp [loop]
  let head : Instr := fun pc top => (if p top then pc+1 else pc+body.length+2,keeps)
  let back : Instr := fun pc _ => (pc-(body.length+1),keeps)
  have start := jump (regs := r) (offset := 0) (next := base+1) sl (by omega) (by simp [loop,test]) (by omega)
  have mid := sl.part [head] body [back] rfl
  have path : Path big (base+1) r u (base+1+body.length) s := h mid
  have last := jump (regs := s) (offset := body.length+1) (next := base) sl (by omega)
    (by simp [loop]) (by omega)
  have last' : Path big (base+1+body.length) s 1 base s := by convert last using 1; omega
  exact (((start.join path).join last').join (rest sl))

#print axioms exe_yes
#print axioms exe_no
#print axioms exe_again
end WidthPaper.ReadTwo.Complete.StackBlocks
