import SemanticCount
import PositiveLine

open Finset CNFTrace CNFCompiler CrownCompose

namespace WidthPaper.FinalEmitter

set_option maxHeartbeats 1000000

private theorem card_out {m tail : Nat} {β : Type} [Fintype β] :
    Fintype.card (Out m β tail) =
      2*m + Fintype.card β + tail + 2*(3*(2*Nat.clog 2 m+1)) := by
  have hr : Fintype.card (Slots m) = 3*(2*Nat.clog 2 m+1) := CrownGadget.crown_helper_count m
  change Fintype.card (((((Fin m ⊕ (Fin m ⊕ β)) ⊕ Slots m) ⊕ Fin tail)) ⊕ Slots m) = _
  simp only [Fintype.card_sum,Fintype.card_fin]
  rw [hr]
  omega

theorem one_final_card (p : SAT3) (h : live p) :
    (hardOutput p false h).finite.elems.card =
      2*FirstCount (OneChecked p h) + 2*p.n + addressWidth p + 2 +
        2*(3*(2*Nat.clog 2 (FirstCount (OneChecked p h))+1)) := by
  let m := FirstCount (OneChecked p h)
  change Fintype.card (Out m (AddrVars (Fin p.n) (Fin (addressWidth p)) ⊕ Fin 1) 1) = _
  rw [card_out]
  have hβ : Fintype.card (AddrVars (Fin p.n) (Fin (addressWidth p)) ⊕ Fin 1) =
      p.n*2+addressWidth p+1 := by
    change Fintype.card (((Fin p.n × Bool) ⊕ Fin (addressWidth p)) ⊕ Fin 1) = _
    simp
  rw [hβ]
  change 2*m+(p.n*2+addressWidth p+1)+1+2*(3*(2*Nat.clog 2 m+1)) =
    2*m+2*p.n+addressWidth p+2+2*(3*(2*Nat.clog 2 m+1))
  omega

theorem zero_final_card (p : SAT3) (h : live p) :
    (hardOutput p true h).finite.elems.card =
      2*FirstCount (ZeroChecked p h) + (2*p.n + addressWidth p + 1) + (3*p.n+1) +
        (3*zeroFirstBudget p h+1) +
        2*(3*(2*Nat.clog 2 (FirstCount (ZeroChecked p h))+1)) := by
  let m := FirstCount (ZeroChecked p h)
  change Fintype.card (Out m (ZeroBeta p) (3*zeroFirstBudget p h+1)) = _
  rw [card_out]
  have hβ : Fintype.card (ZeroBeta p) = (p.n*2+addressWidth p+1)+(3*p.n+1) := by
    change Fintype.card ((((Fin p.n × Bool) ⊕ Fin (addressWidth p)) ⊕ Unit) ⊕ Fin (3*p.n+1)) = _
    simp
  rw [hβ]
  change 2*m+((p.n*2+addressWidth p+1)+(3*p.n+1))+(3*zeroFirstBudget p h+1)+2*(3*(2*Nat.clog 2 m+1)) =
    2*m+(2*p.n+addressWidth p+1)+(3*p.n+1)+(3*zeroFirstBudget p h+1)+2*(3*(2*Nat.clog 2 m+1))
  omega

#print axioms one_final_card
#print axioms zero_final_card

end WidthPaper.FinalEmitter
