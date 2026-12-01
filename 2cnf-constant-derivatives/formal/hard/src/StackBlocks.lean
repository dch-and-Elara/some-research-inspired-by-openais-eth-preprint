import Machine
import Mathlib.Logic.Equiv.Fin.Basic

namespace WidthPaper.FinalHard.Blocks

set_option autoImplicit false

abbrev Bank (k : Nat) := Fin (k+2)
abbrev Store (k : Nat) := Bank k → Word
abbrev Tops (k : Nat) := Bank k → Option Bool
abbrev Ops (k : Nat) := Bank k → StackOp

def tops {k : Nat} (s : Store k) : Tops k := fun i => (s i).head?
def update {k : Nat} (op : Ops k) (s : Store k) : Store k := fun i => (op i).apply (s i)

structure Block (k : Nat) where
  states : Nat
  entry : Fin states
  action : Fin states → Tops k → Option (Fin states × Ops k)

namespace Block

variable {k : Nat}

inductive Exec (B : Block k) : Fin B.states → Store k → Nat → Store k → Prop
  | done {q s} (h : B.action q (tops s) = none) : Exec B q s 1 s
  | step {q q' s op t out} (h : B.action q (tops s) = some (q',op))
      (tail : Exec B q' (update op s) t out) : Exec B q s (t+1) out

abbrev Run (B : Block k) (s : Store k) (t : Nat) (out : Store k) := B.Exec B.entry s t out

def machine (B : Block k) : Machine := ⟨k,B.states,B.entry,B.action⟩

def idle : Ops k := fun _ => .keep

@[simp] theorem update_idle (s : Store k) : update idle s = s := rfl

theorem Exec.physical {B : Block k} {q : Fin B.states} {s z : Store k} {t : Nat}
    (h : B.Exec q s t z) : B.machine.Runs ⟨q,s⟩ t (z ⟨1,by omega⟩) := by
  induction h with
  | done h => exact .halt h
  | step h _ ih => exact .next h ih

private def left {a b : Nat} (q : Fin a) : Fin (a+b) := finSumFinEquiv (.inl q)
private def right {a b : Nat} (q : Fin b) : Fin (a+b) := finSumFinEquiv (.inr q)

private def route {a b : Nat} (q : Fin (a+b)) : Fin a ⊕ Fin b := finSumFinEquiv.symm q

@[simp] private theorem route_left {a b : Nat} (q : Fin a) : route (left (b:=b) q) = .inl q :=
  Equiv.symm_apply_apply _ _

@[simp] private theorem route_right {a b : Nat} (q : Fin b) : route (right (a:=a) q) = .inr q :=
  Equiv.symm_apply_apply _ _

private def shift {a b : Nat} (i : Fin a → Fin b)
    (act : Option (Fin a × Ops k)) : Option (Fin b × Ops k) :=
  act.map (fun (q,op) => (i q,op))

private theorem embed {A B : Block k} (i : Fin A.states → Fin B.states)
    (map : ∀ q s, B.action (i q) s = shift i (A.action q s))
    {q s t z} (h : A.Exec q s t z) : B.Exec (i q) s t z := by
  induction h with
  | done h => exact .done (by rw [map,h]; rfl)
  | step h _ ih => exact .step (by rw [map,h]; rfl) ih

private theorem link {A B : Block k} (i : Fin A.states → Fin B.states) (next : Fin B.states)
    (map : ∀ q s, B.action (i q) s = (shift i (A.action q s)).or (some (next,idle)))
    {q s t z} (h : A.Exec q s t z) {u target} (tail : B.Exec next z u target) :
    B.Exec (i q) s (t+u) target := by
  induction h with
  | @done q s h =>
    have a : B.action (i q) (tops s) = some (next,idle) := by rw [map,h]; rfl
    simpa [Nat.add_comm] using Exec.step a tail
  | @step q q' s op t out h _ ih =>
    have a : B.action (i q) (tops s) = some (i q',op) := by rw [map,h]; rfl
    simpa [Nat.add_right_comm] using Exec.step a (ih tail)

def skip : Block k := ⟨1,0,fun _ _ => none⟩

theorem skip_run (s : Store k) : (skip : Block k).Run s 1 s := .done rfl

def atom (act : Tops k → Ops k) : Block k :=
  ⟨2,0,fun q v => if q = 0 then some (1,act v) else none⟩

theorem atom_run (act : Tops k → Ops k) (s : Store k) :
    (atom act).Run s 2 (update (act (tops s)) s) := .step rfl (.done rfl)

def seq (A B : Block k) : Block k :=
  ⟨A.states+B.states,left A.entry,fun q v =>
    match route q with
    | .inl r => (shift left (A.action r v)).or (some (right B.entry,idle))
    | .inr r => shift right (B.action r v)⟩

theorem seq_run {A B : Block k} {s mid out : Store k} {t u : Nat}
    (h : A.Run s t mid) (j : B.Run mid u out) : (seq A B).Run s (t+u) out :=
  link (B := seq A B) left (right B.entry) (by intro q v; simp [seq]) h
    (embed (B := seq A B) right (by intro q v; simp [seq]) j)

def test (cond : Tops k → Bool) (yes no : Block k) : Block k :=
  ⟨1+(yes.states+no.states),left 0,fun q v =>
    match route q with
    | .inl _ => some (right (if cond v then left yes.entry else right no.entry),idle)
    | .inr r => match route r with
      | .inl i => shift (right ∘ left) (yes.action i v)
      | .inr i => shift (right ∘ right) (no.action i v)⟩

theorem test_yes {cond : Tops k → Bool} {yes no : Block k} {s out : Store k} {t : Nat}
    (hc : cond (tops s) = true) (h : yes.Run s t out) : (test cond yes no).Run s (t+1) out := by
  have jb := embed (B := test cond yes no) (right ∘ left)
    (by intro q v; simp [test,Function.comp_apply]) h
  have start : (test cond yes no).action (test cond yes no).entry (tops s) =
      some (right (left yes.entry),idle) := by simp [test,hc]
  exact .step start jb

theorem test_no {cond : Tops k → Bool} {yes no : Block k} {s out : Store k} {t : Nat}
    (hc : cond (tops s) = false) (h : no.Run s t out) : (test cond yes no).Run s (t+1) out := by
  have jb := embed (B := test cond yes no) (right ∘ right)
    (by intro q v; simp [test,Function.comp_apply]) h
  have start : (test cond yes no).action (test cond yes no).entry (tops s) =
      some (right (right no.entry),idle) := by simp [test,hc]
  exact .step start jb

def loop (cond : Tops k → Bool) (B : Block k) : Block k :=
  ⟨1+B.states,left 0,fun q v =>
    match route q with
    | .inl _ => if cond v then some (right B.entry,idle) else none
    | .inr r => (shift right (B.action r v)).or (some (left 0,idle))⟩

theorem loop_done {cond : Tops k → Bool} {B : Block k} {s : Store k}
    (hc : cond (tops s) = false) : (loop cond B).Run s 1 s :=
  .done (by simp [loop,hc])

theorem loop_step {cond : Tops k → Bool} {B : Block k} {s mid z : Store k} {t u : Nat}
    (hc : cond (tops s) = true) (h : B.Run s t mid) (tail : (loop cond B).Run mid u z) :
    (loop cond B).Run s (t+u+1) z := by
  have jb := link (B := loop cond B) right (left 0)
    (by intro q v; simp [loop]) h tail
  have start : (loop cond B).action (loop cond B).entry (tops s) = some (right B.entry,idle) := by
    simp [loop,hc]
  exact .step start jb

end Block
end WidthPaper.FinalHard.Blocks

#print axioms WidthPaper.FinalHard.Blocks.Block.Exec.physical
#print axioms WidthPaper.FinalHard.Blocks.Block.seq_run
#print axioms WidthPaper.FinalHard.Blocks.Block.loop_step
