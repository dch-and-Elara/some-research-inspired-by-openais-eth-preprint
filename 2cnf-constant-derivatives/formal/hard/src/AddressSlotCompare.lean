import AddressRankReader
import DenseSignedRankOrder

set_option autoImplicit false

namespace WidthPaper.ReductionComplete.Normalize

open FinalHard.Blocks ReadTwo StackWire

private def slotMap (i j : Fin 3) : Bank 12 → Bank 12 :=
  match i.val,j.val with
  | 0,1 => ![0,1,2,3,4,5,6,7,8,9,10,11,12,13]
  | 0,2 => ![0,1,2,3,5,4,6,7,9,8,10,11,12,13]
  | 1,0 => ![0,1,2,4,3,5,8,7,6,9,10,11,12,13]
  | 1,2 => ![0,1,2,4,5,3,8,7,9,6,10,11,12,13]
  | 2,0 => ![0,1,2,5,3,4,9,7,6,8,10,11,12,13]
  | 2,1 => ![0,1,2,5,4,3,9,7,8,6,10,11,12,13]
  | _,_ => id

private def slotPlacement (i j : Fin 3) (h : i ≠ j) : Bank 12 ↪ Bank 12 :=
  ⟨slotMap i j,by fin_cases i <;> fin_cases j <;> first | contradiction | decide⟩

private theorem slotPlacement_values (i j : Fin 3) (h : i ≠ j) :
    let f := slotPlacement i j h
    f 3 = idBank i ∧ f 4 = idBank j ∧ f 6 = signBank i ∧ f 8 = signBank j ∧
      f 10 = 10 ∧ f 11 = 11 ∧ f 12 = 12 := by
  fin_cases i <;> fin_cases j <;> first | contradiction | exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem liftStore_pull {a b : Nat} (f : Bank a ↪ Bank b) (s : Store b) :
    liftStore f s (s ∘ f) = s := by
  funext j
  cases h : location f j with
  | none => simp [liftStore,h]
  | some i =>
    rw [← location_some f h,liftStore_at]
    rfl

theorem liftStore_put_pull {a b : Nat} (f : Bank a ↪ Bank b) (s : Store b)
    (i : Bank a) (w : Word) :
    liftStore f s (put (s ∘ f) i w) = put s (f i) w := by
  funext j
  by_cases eq : j = f i
  · subst j
    simp
  · rw [put_other _ eq]
    cases h : location f j with
    | none => simp [liftStore,h]
    | some v =>
      have q := location_some f h
      have nv : v ≠ i := fun e => eq (q.symm.trans (congrArg f e))
      rw [← q,liftStore_at,put_other _ nv]
      rfl

def compareLoadedSlots (i j : Fin 3) (h : i ≠ j) : Block 12 :=
  liftBlock (slotPlacement i j h) compareSignedOrdinal

theorem compareLoadedSlots_runs (i j : Fin 3) (ne : i ≠ j)
    (s : Store 12) (l r : RankedLiteral)
    (li : s (idBank i) = marks l.2) (ri : s (idBank j) = marks r.2)
    (ls : s (signBank i) = [l.1]) (rs : s (signBank j) = [r.1])
    (clear₁ : s 10 = []) (clear₂ : s 11 = []) :
    ∃ t ≤ 2*min l.2 r.2+15, (compareLoadedSlots i j ne).Run s t
      (put s 12 (decide (signedOrdinal l.1 l.2 < signedOrdinal r.1 r.2)::s 12)) := by
  let f := slotPlacement i j ne
  let p := s ∘ f
  obtain ⟨a,b,c,d,e,g,k⟩ := slotPlacement_values i j ne
  change f 3 = idBank i at a
  change f 4 = idBank j at b
  change f 6 = signBank i at c
  change f 8 = signBank j at d
  change f 10 = 10 at e
  change f 11 = 11 at g
  change f 12 = 12 at k
  obtain ⟨t,ht,rt⟩ := compareSignedOrdinal_runs p l.2 r.2 l.1 r.1
    (by simp only [p,Function.comp_apply,a,li]) (by simp only [p,Function.comp_apply,b,ri])
    (by simp only [p,Function.comp_apply,c,ls]) (by simp only [p,Function.comp_apply,d,rs])
    (by simp only [p,Function.comp_apply,e,clear₁]) (by simp only [p,Function.comp_apply,g,clear₂])
  have lifted := liftRun f s rt
  change (compareLoadedSlots i j ne).Run (liftStore f s (s ∘ f)) t
    (liftStore f s (put (s ∘ f) 12
      (decide (signedOrdinal l.1 l.2 < signedOrdinal r.1 r.2)::(s ∘ f) 12))) at lifted
  rw [liftStore_pull,liftStore_put_pull,k,Function.comp_apply,k] at lifted
  exact ⟨t,ht,lifted⟩

#print axioms compareLoadedSlots_runs

end WidthPaper.ReductionComplete.Normalize

