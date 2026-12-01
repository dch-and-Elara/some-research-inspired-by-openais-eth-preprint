import DenseStackPlacement

set_option autoImplicit false

namespace WidthPaper.ReductionComplete.StackWire

open FinalHard.Blocks

/-- Two disjoint physical bank groups for placing complete verified
blocks side by side. Each group has its own original I/O banks. -/
def firstBanks (a b : Nat) : Bank a ↪ Bank (a+b+2) :=
  ⟨fun i => ⟨i.val,by have h := i.isLt; omega⟩,by
    intro i j e
    exact Fin.ext (congrArg (fun j : Bank (a+b+2) => j.val) e)⟩

def nextBanks (a b : Nat) : Bank b ↪ Bank (a+b+2) :=
  ⟨fun i => ⟨a+2+i.val,by have h := i.isLt; omega⟩,by
    intro i j e
    have h := congrArg (fun j : Bank (a+b+2) => j.val) e
    change a+2+i.val = a+2+j.val at h
    exact Fin.ext (by omega)⟩

def twoStores {a b : Nat} (p : Store a) (q : Store b) : Store (a+b+2) := fun j =>
  if h : j.val < a+2 then p ⟨j.val,h⟩ else q ⟨j.val-(a+2),by have h' := j.isLt; omega⟩

@[simp] theorem twoStores_left {a b : Nat} (p : Store a) (q : Store b) (i : Bank a) :
    twoStores p q (firstBanks a b i) = p i := by
  have h : (firstBanks a b i).val < a+2 := i.isLt
  unfold twoStores
  rw [dif_pos h]
  rfl

@[simp] theorem twoStores_right {a b : Nat} (p : Store a) (q : Store b) (i : Bank b) :
    twoStores p q (nextBanks a b i) = q i := by
  have h : ¬(nextBanks a b i).val < a+2 := by
    change ¬a+2+i.val < a+2
    omega
  unfold twoStores
  rw [dif_neg h]
  apply congrArg q
  apply Fin.ext
  change a+2+i.val-(a+2) = i.val
  omega

theorem bank_groups_disjoint {a b : Nat} (i : Bank a) (j : Bank b) :
    firstBanks a b i ≠ nextBanks a b j := by
  intro e
  have h := congrArg (fun k : Bank (a+b+2) => k.val) e
  have bound := i.isLt
  change i.val = a+2+j.val at h
  omega

private theorem theBanks {a b : Nat} {j : Bank (a+b+2)} :
    (∃ i, firstBanks a b i = j) ∨ (∃ i, nextBanks a b i = j) := by
  by_cases h : j.val < a+2
  · exact Or.inl ⟨⟨j.val,h⟩,rfl⟩
  · have bound := j.isLt
    exact Or.inr ⟨⟨j.val-(a+2),by omega⟩,Fin.ext (by
      change a+2+(j.val-(a+2)) = j.val
      omega)⟩

private theorem noLocation {a b : Nat} (f : Bank a ↪ Bank b) (j : Bank b)
    (no : ∀ i, f i ≠ j) : location f j = none := by
  cases h : location f j with
  | none => rfl
  | some i => exact False.elim (no i (location_some f h))

theorem lift_first {a b : Nat} (p p' : Store a) (q : Store b) :
    liftStore (firstBanks a b) (twoStores p q) p' = twoStores p' q := by
  funext j
  rcases (theBanks (j:=j)) with ⟨i,rfl⟩ | ⟨i,rfl⟩
  · simp
  · have e := noLocation (firstBanks a b) (nextBanks a b i) (fun j => bank_groups_disjoint j i)
    simp [liftStore,e]

theorem lift_next {a b : Nat} (p : Store a) (q q' : Store b) :
    liftStore (nextBanks a b) (twoStores p q) q' = twoStores p q' := by
  funext j
  rcases (theBanks (j:=j)) with ⟨i,rfl⟩ | ⟨i,rfl⟩
  · have e := noLocation (nextBanks a b) (firstBanks a b i) (fun j => (bank_groups_disjoint i j).symm)
    simp [liftStore,e]
  · simp

@[simp] theorem twoStores_put_first {a b : Nat} (p : Store a) (q : Store b) (i : Bank a) (w : Word) :
    put (twoStores p q) (firstBanks a b i) w = twoStores (put p i w) q := by
  funext j
  rcases (theBanks (j:=j)) with ⟨k,rfl⟩ | ⟨k,rfl⟩
  · by_cases e : k = i
    · subst k
      simp
    · simp only [put_other _ (fun h => e ((firstBanks a b).injective h)),twoStores_left,
        put_other _ e]
  · simp only [put_other _ (bank_groups_disjoint i k).symm,twoStores_right]

@[simp] theorem twoStores_put_next {a b : Nat} (p : Store a) (q : Store b) (i : Bank b) (w : Word) :
    put (twoStores p q) (nextBanks a b i) w = twoStores p (put q i w) := by
  funext j
  rcases (theBanks (j:=j)) with ⟨k,rfl⟩ | ⟨k,rfl⟩
  · simp only [put_other _ (bank_groups_disjoint k i),twoStores_left]
  · by_cases e : k = i
    · subst k
      simp
    · simp only [put_other _ (fun h => e ((nextBanks a b).injective h)),twoStores_right,
        put_other _ e]

theorem lift_first_run {a b : Nat} {A : Block a} {p p' : Store a} {t : Nat}
    (q : Store b) (r : A.Run p t p') :
    (liftBlock (firstBanks a b) A).Run (twoStores p q) t (twoStores p' q) := by
  have h := liftRun (firstBanks a b) (twoStores p q) r
  rw [lift_first,lift_first] at h
  exact h

theorem lift_next_run {a b : Nat} {B : Block b} {q q' : Store b} {t : Nat}
    (p : Store a) (r : B.Run q t q') :
    (liftBlock (nextBanks a b) B).Run (twoStores p q) t (twoStores p q') := by
  have h := liftRun (nextBanks a b) (twoStores p q) r
  rw [lift_next,lift_next] at h
  exact h

theorem twoStores_initial {a b : Nat} (A : Block a) (B : Block (a+b+2)) (w : Word) :
    twoStores (A.machine.initial w).stack (fun _ : Bank b => []) =
      (B.machine.initial w).stack := by
  funext j
  rcases (theBanks (j:=j)) with ⟨i,rfl⟩ | ⟨i,rfl⟩
  · rw [twoStores_left]
    rfl
  · rw [twoStores_right]
    change [] = if a+2+i.val = 0 then w else []
    rw [if_neg (by omega)]

#print axioms lift_first_run
#print axioms lift_next_run
#print axioms twoStores_initial

end WidthPaper.ReductionComplete.StackWire

