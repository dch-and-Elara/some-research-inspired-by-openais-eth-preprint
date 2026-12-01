import StackBlocks

namespace WidthPaper.ReadTwo.Complete.StackBlocks
set_option autoImplicit false

def tops (r : Bank Word) : Top := fun j => (r j).head?
def applyOps (o : Ops) (r : Bank Word) : Bank Word := fun j => (o j).apply (r j)

structure Slice (big : Code) (base : Nat) (c : Code) : Prop where
  bound : base+c.length ≤ big.length
  atPC : ∀ (i : Fin c.length), big[base+i.val]? = some c[i.val]

theorem Slice.part {big c : Code} {base : Nat} (h : Slice big base c)
    (l m r : Code) (eq : c = l++m++r) : Slice big (base+l.length) m := by
  subst c
  constructor
  · have hb := h.bound
    simp only [List.length_append] at hb
    omega
  · intro k
    have inside : l.length+k.val < (l++m++r).length := by simp; omega
    have eq := h.atPC ⟨_,inside⟩
    rw [Nat.add_assoc]
    change big[base+(l.length+k.val)]? = some ((l++m++r)[l.length+k.val]) at eq
    rw [List.getElem_append_left (by simp),List.getElem_append_right (by omega)] at eq
    simpa only [Nat.add_sub_cancel_left] using eq

inductive Path (big : Code) : Nat → Bank Word → Nat → Nat → Bank Word → Prop
  | done (pc regs) : Path big pc regs 0 pc regs
  | step {pc regs next ops t last final instruction}
      (fetch : big[pc]? = some instruction) (go : instruction pc (tops regs) = (next,ops))
      (inRange : next ≤ big.length)
      (later : Path big next (applyOps ops regs) t last final) :
      Path big pc regs (t+1) last final

theorem Path.join {big : Code} {p q z a b : Nat} {r s f : Bank Word}
    (hr : Path big p r a q s) (hs : Path big q s b z f) : Path big p r (a+b) z f := by
  induction hr with
  | done => simpa using hs
  | step fetch go h _ ih =>
    simpa only [Nat.add_right_comm] using Path.step fetch go h (ih hs)

def frame (big : Code) (pc : Nat) (h : pc ≤ big.length) (r : Bank Word) : Frame (runMachine big) :=
  ⟨⟨pc,by change pc < big.toArray.size+1; simpa only [List.size_toArray] using Nat.lt_succ_of_le h⟩,r⟩

theorem Path.real {big : Code} {p q t : Nat} {r s : Bank Word} (run : Path big p r t q s)
    (hp : p ≤ big.length) (hq : q ≤ big.length) :
    StackSteps (runMachine big) (frame big p hp r) t (frame big q hq s) := by
  induction run with
  | done => exact .nil _
  | @step pc regs next ops t last final ins fetch go lim _ ih =>
    have hi : pc < big.length := by
      by_contra! h
      simp [List.getElem?_eq_none h] at fetch
    have selected : big[pc] = ins := by simpa [hi] using fetch
    have h : (runMachine big).action (frame big pc hp regs).state (tops regs) =
        some ((frame big next lim (applyOps ops regs)).state,ops) := by
      change List.get big ⟨pc,hi⟩ = ins at selected
      simp only [runMachine,frame,List.size_toArray,List.getElem_toArray,dif_pos hi,selected,go,dif_pos lim]
    exact StackSteps.cons h (ih lim hq)

def Exec (c : Code) (regs : Bank Word) (time : Nat) (result : Bank Word) : Prop :=
  ∀ ⦃big base⦄, Slice big base c → Path big base regs time (base+c.length) result

theorem exe_nil (r : Bank Word) : Exec [] r 0 r := by intro big base sl; exact .done _ _

theorem exe_append {a b : Code} {r s f : Bank Word} {u v : Nat}
    (ha : Exec a r u s) (hb : Exec b s v f) : Exec (a++b) r (u+v) f := by
  intro big base sl
  have l := sl.part [] a b rfl
  have rr := sl.part a b [] (by simp)
  simp only [List.length_nil,Nat.add_zero] at l
  simpa only [List.length_append,Nat.add_assoc] using (ha l).join (hb rr)

theorem exe_atom (f : Top → Ops) (r : Bank Word) :
    Exec (atom f) r 1 (applyOps (f (tops r)) r) := by
  intro big base sl
  exact Path.step (sl.atPC ⟨0,by exact Nat.zero_lt_one⟩) rfl sl.bound (.done _ _)

theorem root_slice (c : Code) : Slice c 0 c := by
  constructor
  · simp
  · intro k
    simp [k.isLt]

theorem exec_program {c : Code} {r : Bank Word} {w : Word} {t : Nat}
    (h : Exec c ((runMachine c).initial w).stack t r) :
    (Program.primitive (runMachine c)).Runs w (t+1) (r 1) := by
  have path := (h (root_slice c)).real (by omega) (by simp)
  have hn : (runMachine c).action (frame c (0+c.length) (by simp) r).state (tops r) = none := by
    simp [runMachine,frame]
  exact .primitive (path.run (.halt hn))

#print axioms exec_program
end WidthPaper.ReadTwo.Complete.StackBlocks
