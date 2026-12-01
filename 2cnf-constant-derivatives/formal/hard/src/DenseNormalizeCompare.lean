import DenseNormalizeRegisters

set_option autoImplicit false

namespace WidthPaper.ReductionComplete.Normalize

open FinalHard.Blocks ReadTwo StackWire

/-- Apply the verified restoring comparator to arbitrary loaded operand
banks. Banks 10 and 11 are scratch and bank 12 holds the flags. -/
private def cmpMap (a b : Bank 12) : Bank 6 → Bank 12 :=
  ![0,1,a,b,10,11,12,13]

private def cmpPlace (a b : Bank 12)
    (ha : a.val ∈ ([3,4,5] : List Nat)) (hb : b.val ∈ ([3,4,5] : List Nat))
    (hne : a ≠ b) : Bank 6 ↪ Bank 12 := ⟨cmpMap a b,by
      have na : a.val ≠ 0 ∧ a.val ≠ 1 ∧ a.val ≠ 10 ∧ a.val ≠ 11 ∧ a.val ≠ 12 ∧ a.val ≠ 13 := by
        simp at ha; omega
      have nb : b.val ≠ 0 ∧ b.val ≠ 1 ∧ b.val ≠ 10 ∧ b.val ≠ 11 ∧ b.val ≠ 12 ∧ b.val ≠ 13 := by
        simp at hb; omega
      intro i j h
      have hv := congrArg Fin.val h
      fin_cases i <;> fin_cases j <;> first
      | rfl
      | exact (hne h).elim
      | exact (hne h.symm).elim
      | (simp [cmpMap] at hv; try omega)⟩

private theorem cmp_ref (a b : Bank 12) (ha : a.val ∈ ([3,4,5] : List Nat))
    (hb : b.val ∈ ([3,4,5] : List Nat)) (hne : a ≠ b) (s : Store 12) :
    liftStore (cmpPlace a b ha hb hne) s
      (DenseOrder.compareState (fun i => s (cmpMap a b i)) (s a) (s b) (s 10) (s 11) (s 12)) = s := by
  funext j
  cases h : location (cmpPlace a b ha hb hne) j with
  | none => simp [liftStore,h]
  | some i =>
    have hv := location_some (cmpPlace a b ha hb hne) h
    simp only [liftStore,h,Option.map_some,Option.getD_some]
    rw [← hv]
    fin_cases i <;> rfl

private theorem cmp_out (a b : Bank 12) (ha : a.val ∈ ([3,4,5] : List Nat))
    (hb : b.val ∈ ([3,4,5] : List Nat)) (hne : a ≠ b) (s : Store 12) (flag : Bool) :
    liftStore (cmpPlace a b ha hb hne) s
      (DenseOrder.compareState (fun i => s (cmpMap a b i)) (s a) (s b) (s 10) (s 11) (flag::s 12)) =
      put s 12 (flag::s 12) := by
  funext j
  by_cases e : j = 12
  · subst j
    have b12 : cmpPlace a b ha hb hne 6 = 12 := rfl
    rw [← b12, liftStore_at, b12,put_here]
    rfl
  cases h : location (cmpPlace a b ha hb hne) j with
  | none => simp [liftStore,h,put,e]
  | some i =>
    have hv := location_some (cmpPlace a b ha hb hne) h
    simp only [liftStore,h,Option.map_some,Option.getD_some,put_other _ e]
    rw [← hv]
    fin_cases i <;> first
    | rfl
    | exact (e hv.symm).elim

def compareAt (a b : Bank 12) (ha : a.val ∈ ([3,4,5] : List Nat))
    (hb : b.val ∈ ([3,4,5] : List Nat)) (hne : a ≠ b) : Block 12 :=
  liftBlock (cmpPlace a b ha hb hne) DenseOrder.compare

theorem compareAt_runs (a b : Bank 12) (ha : a.val ∈ ([3,4,5] : List Nat))
    (hb : b.val ∈ ([3,4,5] : List Nat)) (hne : a ≠ b) (s : Store 12)
    (i j : Nat) (hi : s a = StackHeader.payload i) (hj : s b = StackHeader.payload j)
    (t₁ : s 10 = []) (t₂ : s 11 = []) :
    ∃ t ≤ 2*min (s a).length (s b).length+3,
      (compareAt a b ha hb hne).Run s t (put s 12 (decide (i < j)::s 12)) := by
  obtain ⟨t,ht,hr⟩ := DenseOrder.compare_runs (fun k => s (cmpMap a b k)) i j (s 12)
  have hr' : DenseOrder.compare.Run
      (DenseOrder.compareState (fun k => s (cmpMap a b k)) (s a) (s b) (s 10) (s 11) (s 12)) t
      (DenseOrder.compareState (fun k => s (cmpMap a b k)) (s a) (s b) (s 10) (s 11)
        (decide (i < j)::s 12)) := by
    simpa only [hi,hj,t₁,t₂] using hr
  have x := liftRun (cmpPlace a b ha hb hne) s hr'
  rw [cmp_ref,cmp_out] at x
  exact ⟨t,by simpa only [hi,hj] using ht,x⟩

#print axioms compareAt_runs

end WidthPaper.ReductionComplete.Normalize

