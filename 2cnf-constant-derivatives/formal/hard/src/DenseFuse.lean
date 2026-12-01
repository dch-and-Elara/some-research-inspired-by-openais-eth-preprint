import DensePrimitiveBlock

set_option autoImplicit false

namespace WidthPaper.ReductionComplete.StackWire

open FinalHard.Blocks

def leftBank (a b : Nat) : Bank a ↪ Bank (a+b+1) :=
  ⟨fun i => ⟨if i.val = 0 then 0 else i.val+1,by
    split <;> have h := i.isLt <;> omega⟩,by
    intro i j h
    apply Fin.ext
    have eq := congrArg Fin.val h
    change (if i.val = 0 then 0 else i.val+1) =
      (if j.val = 0 then 0 else j.val+1) at eq
    split at eq <;> split at eq <;> omega⟩

def rightBank (a b : Nat) : Bank b ↪ Bank (a+b+1) :=
  ⟨fun i => ⟨if i.val = 0 then 2 else if i.val = 1 then 1 else a+i.val+1,by
    have h := i.isLt
    by_cases h₀ : i.val = 0 <;> by_cases h₁ : i.val = 1 <;>
      simp only [h₀,h₁,if_true,if_false,Nat.one_ne_zero,Nat.zero_ne_one] <;> omega⟩,by
    intro i j h
    apply Fin.ext
    have eq := congrArg Fin.val h
    change (if i.val = 0 then 2 else if i.val = 1 then 1 else a+i.val+1) =
      (if j.val = 0 then 2 else if j.val = 1 then 1 else a+j.val+1) at eq
    by_cases h₀ : i.val = 0 <;> by_cases h₁ : i.val = 1 <;>
      by_cases r₀ : j.val = 0 <;> by_cases r₁ : j.val = 1 <;>
      simp only [h₀,h₁,r₀,r₁,if_true,if_false,Nat.one_ne_zero,Nat.zero_ne_one] at eq <;> omega⟩

private theorem link_only {a b : Nat} {i : Bank a} {j : Bank b}
    (h : leftBank a b i = rightBank a b j) : i = 1 ∧ j = 0 := by
  have eq := congrArg Fin.val h
  change (if i.val = 0 then 0 else i.val+1) =
    (if j.val = 0 then 2 else if j.val = 1 then 1 else a+j.val+1) at eq
  have il := i.isLt
  constructor <;> apply Fin.ext
  · change i.val = 1
    by_cases e : i.val = 0 <;> by_cases j₀ : j.val = 0 <;> by_cases j₁ : j.val = 1 <;>
      simp only [e,j₀,j₁,if_true,if_false,Nat.one_ne_zero,Nat.zero_ne_one] at eq <;> omega
  · change j.val = 0
    by_cases e : i.val = 0 <;> by_cases j₀ : j.val = 0 <;> by_cases j₁ : j.val = 1 <;>
      simp only [e,j₀,j₁,if_true,if_false,Nat.one_ne_zero,Nat.zero_ne_one] at eq <;> omega

/-- A fused machine shares exactly the producer output bank with the
consumer input bank. Each transition is one of the original primitive
steps or the idle transfer of control at the shared bank. -/
def fuse (m n : Machine) : Block (m.work+n.work+1) :=
  (liftBlock (leftBank m.work n.work) (asBlock m)).seq
    (liftBlock (rightBank m.work n.work) (asBlock n))

theorem fuse_runs {m n : Machine} {input mid output : Word} {t u : Nat}
    (p : m.Runs (m.initial input) t mid) (q : n.Runs (n.initial mid) u output) :
    (fuse m n).machine.Runs ((fuse m n).machine.initial input) (t+u) output := by
  let l := leftBank m.work n.work
  let r := rightBank m.work n.work
  let empty : Store (m.work+n.work+1) := fun _ => []
  obtain ⟨z,hr,hmid,elseEmpty⟩ := primitive_on_banks l empty p
  have e₁ : liftStore l empty (m.initial input).stack =
      ((fuse m n).machine.initial input).stack := by
    funext j
    by_cases e : j = l 0
    · subst j
      rw [liftStore_at]
      rfl
    · have nz : j ≠ 0 := e
      cases h : location l j with
      | none => simp [liftStore,h,empty,Machine.initial,nz]
      | some i =>
        have p := location_some l h
        have ni : i ≠ 0 := fun h => e (p.symm.trans (congrArg l h))
        simp [liftStore,h,Machine.initial,ni,nz]
  obtain ⟨y,hs,hy,_⟩ := primitive_on_banks r z q
  have e₂ : liftStore r z (n.initial mid).stack = z := by
    funext j
    cases h : location r j with
    | none => simp [liftStore,h]
    | some i =>
      have eq := location_some r h
      rw [← eq,liftStore_at]
      by_cases e : i = 0
      · subst i
        exact hmid.symm
      · have ni : i.val ≠ 0 := fun h => e (Fin.ext h)
        simp only [Machine.initial,ni,if_false]
        symm
        exact elseEmpty _ (fun j h => e (link_only h).2)
  rw [e₁] at hr
  rw [e₂] at hs
  have go := Block.seq_run hr hs
  exact hy ▸ go.physical

def flatten : Program → Machine
  | .primitive m => m
  | .then p q => (fuse (flatten p) (flatten q)).machine

/-- Every successful execution of the published sequential semantics
has a single primitive execution with exactly the same output and no
greater transition count. -/
theorem flatten_runs {p : Program} {input output : Word} {t : Nat}
    (h : p.Runs input t output) :
    ∃ u ≤ t, (flatten p).Runs ((flatten p).initial input) u output := by
  induction h with
  | primitive h => exact ⟨_,le_rfl,h⟩
  | «then» _ _ ih₁ ih₂ =>
    obtain ⟨a,ha,r⟩ := ih₁
    obtain ⟨b,hb,s⟩ := ih₂
    exact ⟨a+b,by omega,fuse_runs r s⟩

#print axioms fuse_runs
#print axioms flatten_runs

end WidthPaper.ReductionComplete.StackWire

