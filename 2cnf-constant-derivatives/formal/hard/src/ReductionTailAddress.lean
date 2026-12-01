import ReductionGraph

set_option autoImplicit false

namespace WidthPaper.ReductionComplete

open Finset CNFTrace CNFCompiler CrownCompose Emitter FinalTail FinalEmitter

noncomputable def baseAddress {a m p : Nat} (h : 3*m ≤ a) :
    (Fin (helperIds a m).length ⊕ (Fin m ⊕ Fin p)) ≃ Fin (a+p) :=
  ((Equiv.sumAssoc _ _ _).symm.trans
    (Equiv.sumCongr (helperPublicNumber h) (Equiv.refl _))).trans finSumFinEquiv

theorem baseAddress_helper {a m p : Nat} (h : 3*m ≤ a) (i : Fin (helperIds a m).length) :
    (baseAddress (p := p) h (.inl i)).val = helperNumber a m i := rfl

theorem baseAddress_public {a m p : Nat} (h : 3*m ≤ a) (i : Fin m) :
    (baseAddress (p := p) h (.inr (.inl i))).val = 3*i.val := rfl

theorem baseAddress_payload {a m p : Nat} (h : 3*m ≤ a) (i : Fin p) :
    (baseAddress h (.inr (.inr i))).val = a+i.val := rfl

/-- Number the inner markers after the old graph, the rectangle triples
after the inner markers, and the outer markers after the second payload. -/
noncomputable def tailAddress {a m p q : Nat} (h : 3*m ≤ a) :
    Out (helperIds a m).length (Fin m ⊕ Fin p) q ≃
      Fin (a+p+(helperIds a m).length+guardCount (helperIds a m).length+
        q+guardCount (helperIds a m).length) :=
  let base := baseAddress (p := p) h
  let markers := (Equiv.sumComm _ _).trans ((Equiv.sumCongr base (Equiv.refl _)).trans finSumFinEquiv)
  let layer := (Equiv.sumCongr markers (slotNumber _)).trans finSumFinEquiv
  let withPath := (Equiv.sumCongr layer (Equiv.refl (Fin q))).trans finSumFinEquiv
  (Equiv.sumCongr withPath (slotNumber _)).trans finSumFinEquiv

theorem tailAddress_inner {a m p q : Nat} (h : 3*m ≤ a)
    (v : InnerOld (helperIds a m).length (Fin m ⊕ Fin p)) :
    (tailAddress (q := q) h (.inl (.inl (.inl (.inr v))))).val = (baseAddress h v).val := rfl

theorem tailAddress_marker {a m p q : Nat} (h : 3*m ≤ a)
    (i : Fin (helperIds a m).length) :
    (tailAddress (p := p) (q := q) h (.inl (.inl (.inl (.inl i))))).val = (a+p)+i.val := rfl

theorem tailAddress_rectangle {a m p q : Nat} (h : 3*m ≤ a)
    (i : Slots (helperIds a m).length) :
    (tailAddress (p := p) (q := q) h (.inl (.inl (.inr i)))).val =
      a+p+(helperIds a m).length+(slotNumber _ i).val := rfl

theorem tailAddress_payload {a m p q : Nat} (h : 3*m ≤ a) (i : Fin q) :
    (tailAddress (p := p) h (.inl (.inr i))).val =
      a+p+(helperIds a m).length+guardCount (helperIds a m).length+i.val := rfl

theorem tailAddress_outer {a m p q : Nat} (h : 3*m ≤ a)
    (i : Slots (helperIds a m).length) :
    (tailAddress (p := p) (q := q) h (.inr i)).val =
      a+p+(helperIds a m).length+guardCount (helperIds a m).length+q+(slotNumber _ i).val := rfl

#print axioms tailAddress
#print axioms tailAddress_outer

end WidthPaper.ReductionComplete


