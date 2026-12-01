import RowSchedule
import ActualInputNumbering
import Mathlib.Order.Fin.Basic

open CNFTrace CNFCompiler

namespace WidthPaper.FinalEmitter

/-- Sorting by sparse keys gives the numeric rank of any supplied
order-preserving enumeration of all vertices. -/
theorem orderByKey_eq_of_strict {A : Type} [Fintype A] (key : A → Nat)
    {n : Nat} (e : A ≃ Fin n) (he : StrictMono (key ∘ e.symm)) (a : A) :
    (orderByKey key a).val = (e a).val := by
  let q := (orderByKey key).symm.trans e
  have hm : Monotone q := by
    intro x y hxy
    have hk := order_key_mono key hxy
    apply he.le_iff_le.mp
    simpa [Function.comp_def,q] using hk
  have hstrict := hm.strictMono_of_injective q.injective
  let ord : Fin (Fintype.card A) ≃o Fin n := ⟨q,fun {x y} => hstrict.le_iff_le⟩
  have h := Fin.coe_orderIso_apply ord (orderByKey key a)
  simpa [ord,q] using h.symm

theorem fallback_order_number {I : Type} [DecidableEq I] [Fintype I]
    (rank : I → Nat) (n g : Nat) (hi : Function.Injective rank) (hm : ∀ x, rank x < n)
    (hc : Fintype.card I = n) (v : I ⊕ Fin g) :
    (orderByKey (Sum.elim rank (fun j : Fin g => Fintype.card I+j.val)) v).val =
      (typedWireEquiv rank n g hi hm hc v).val := by
  let e := typedWireEquiv rank n g hi hm hc
  apply orderByKey_eq_of_strict _ e _ v
  have hKey (x : I ⊕ Fin g) :
      Sum.elim rank (fun j : Fin g => Fintype.card I+j.val) x = (e x).val := by
    rw [typedWireEquiv_val]
    cases x <;> simp [typedNumber,hc]
  intro a b hab
  simpa only [Function.comp_apply,hKey,Equiv.apply_symm_apply] using hab

theorem one_fallback_number (p : SAT3) (h : live p)
    (v : AddrVars (Fin p.n) (Fin (addressWidth p)) ⊕ Fin (OneChecked p h).table.length) :
    (orderByKey (Sum.elim publicRankOne
      (fun j : Fin (OneChecked p h).table.length =>
        Fintype.card (AddrVars (Fin p.n) (Fin (addressWidth p)))+j.val)) v).val =
      (oneNumericWires p h v).val :=
  fallback_order_number _ _ _ publicRankOne_injective publicRankOne_bound (publicCardOne ..) v

theorem zero_fallback_number (p : SAT3) (h : live p)
    (v : ZeroVars (Fin p.n) (Fin (addressWidth p)) ⊕ Fin (ZeroChecked p h).table.length) :
    (orderByKey (Sum.elim publicRankZero
      (fun j : Fin (ZeroChecked p h).table.length =>
        Fintype.card (ZeroVars (Fin p.n) (Fin (addressWidth p)))+j.val)) v).val =
      (zeroNumericWires p h v).val :=
  fallback_order_number _ _ _ publicRankZero_injective publicRankZero_bound (publicCardZero ..) v

#print axioms one_fallback_number
#print axioms zero_fallback_number

end WidthPaper.FinalEmitter
