import ReductionNormalizedGraph

set_option autoImplicit false
set_option maxHeartbeats 900000

namespace WidthPaper.ReductionComplete

open Finset CNFTrace CNFCompiler CrownCompose Emitter FinalTail FinalEmitter

/-- Add the first disjoint payload, preserving the exact incidence list
of the previous graph. -/
theorem extend_first {I : Type} [Fintype I] [DecidableEq I] (c : Checked I)
    {a m n : Nat} (z : Bool) (ha : 3*m ≤ a)
    (hl : (helperIds a m).length = FirstCount c) (rank : I ≃ Fin m)
    (order : Helpers c ≃ Fin (FirstCount c)) (es : List RawEdge)
    (he : Presents (fun v : NormalVertex c => (helperPublicNumber ha
      ((Equiv.sumCongr (finCongr hl).symm rank) v)).val) (normalGraph c order) es) :
    let p := payloadSize z n
    let nn := Equiv.sumCongr (finCongr hl).symm (Equiv.sumCongr rank (Equiv.refl (Fin p)))
    let e := Equiv.sumAssoc (Fin (FirstCount c)) I (Fin p)
    let G := relabelEdges e.toEmbedding (sumEdges (normalGraph c order) (payloadEdges z n))
    Presents (fun i => (baseAddress ha (nn i)).val) G
      (es ++ ((pathPairs a p).map fun (u,v) => positiveEdge u v)) := by
  dsimp only
  apply presents_relabel
  apply (presents_congr (g := Sum.elim (fun v => (helperPublicNumber ha
    ((Equiv.sumCongr (finCongr hl).symm rank) v)).val) (fun i => a+i.val)) ?_ _ _).mpr
    (presents_join he (payload_presents a z n))
  rintro ((i|i)|i) <;> rfl

#print axioms extend_first

end WidthPaper.ReductionComplete

