import NumericSites

open CNFTrace CNFCompiler Finset

namespace WidthPaper.FinalEmitter

/-- Counts the exact helper bank at the point where the executable
emitter adds parity padding. The subtraction removes precisely one
public terminal per public input, leaving the other triangle sites. -/
theorem actual_prefix_dimensions {I : Type} [Fintype I] [DecidableEq I] (c : Checked I)
    (rank : I → Nat) (m : Nat) (hr : Function.Injective rank) (hm : ∀ v, rank v < m)
    (hc : Fintype.card I = m) (F : Emitter.WireCNF (m+c.table.length))
    (hk : (typedRowList c).length = F.length) :
    let base := Emitter.triangleInstance F 0
    base.n - m = Fintype.card (GateHidden c) ∧
      base.n - m + padCount (base.n - m) = FirstCount c := by
  classical
  have hsite := Fintype.card_congr (numericSiteNumber c rank m hr hm hc hk)
  have hsplit := Fintype.card_congr (netSites c.gates)
  simp only [Fintype.card_fin] at hsite
  change Fintype.card (I ⊕ GateHidden c) = Fintype.card (GateVertex c) at hsplit
  rw [Fintype.card_sum,hc] at hsplit
  have hprivate : 3*(m+c.table.length+F.length)-m = Fintype.card (GateHidden c) := by
    change m + Fintype.card (GateHidden c) = Fintype.card (GateVertex c) at hsplit
    omega
  change 3*(m+c.table.length+F.length)-m = Fintype.card (GateHidden c) ∧ _
  refine ⟨hprivate,?_⟩
  change 3*(m+c.table.length+F.length)-m +
      padCount (3*(m+c.table.length+F.length)-m) = _
  rw [hprivate]
  simp only [Fintype.card_sum,Fintype.card_fin]

#print axioms actual_prefix_dimensions

end WidthPaper.FinalEmitter
