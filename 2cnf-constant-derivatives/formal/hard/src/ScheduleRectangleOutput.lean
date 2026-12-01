import ScheduleRectangleEdges
import SchedulePayload

set_option autoImplicit false

namespace WidthPaper.ReductionComplete.Normalize

open FinalHard.Blocks StackWire ReadTwo FinalTail

open private WidthPaper.ReductionComplete.Normalize.endpointWire from ScheduleRectangleEdges

private abbrev endpoints := WidthPaper.ReductionComplete.Normalize.endpointWire
private def rectFirst := firstBanks 26 12
private def rectLast := nextBanks 26 12
private def rectPath := firstBanks 12 12
private def rectLeft := nextBanks 12 12

def rectangleEdgeBlock : Block 40 :=
  (liftBlock rectFirst
    ((liftBlock rectPath payloadPath).seq
      ((copyForward (rectPath 8) (rectLeft 8) (rectLeft 9)).seq
        (liftBlock rectLeft emitAnchorEdges)))).seq
    ((copyForward (rectFirst (rectLeft 8)) (rectLast 8) (rectLast 9)).seq
      (liftBlock rectLast emitAnchorEdges))

def rectangleEdgeInput (a : Nat) (left right : List Nat) (out : Word) : Store 40 :=
  twoStores
    (twoStores (payloadStore 2 a out) (anchorStore (endpoints left) a []))
    (anchorStore (endpoints right) (a+2) [])

private theorem copyToAnchor {k : Nat} (j : Bank k) (s : Store k)
    (wire : Word) (a : Nat) :
    let l := firstBanks k 12
    let r := nextBanks k 12
    (copyForward (l j) (r 8) (r 9)).Run (twoStores s (anchorStore wire a []))
      (6*(s j).length+2) (twoStores s (anchorStore wire a (s j))) := by
  dsimp only
  let l := firstBanks k 12
  let r := nextBanks k 12
  let q := anchorStore wire a []
  have ne : r 8 ≠ r 9 := fun h => (by decide : (8 : Bank 12) ≠ 9) (r.injective h)
  have R := copyForward_runs (l j) (r 8) (r 9) (bank_groups_disjoint _ _)
    (bank_groups_disjoint _ _) ne (twoStores s q) ((twoStores_right s q 9).trans rfl)
  simp only [l,r,twoStores_left,twoStores_right,twoStores_put_next,show q 8 = [] from rfl,List.append_nil] at R
  have fmt : put q 8 (s j) = anchorStore wire a (s j) := by
    funext i
    fin_cases i <;> rfl
  rwa [fmt] at R

private theorem rectangleTwoRows (a : Nat) :
    (pathPairs a 3).map (fun (x,y) => positiveRow x y) =
      [positiveRow a (a+1),positiveRow (a+1) (a+2)] := rfl

/-- Actual output of both internal links and the two attachment lists
of one rectangle, preserving the exact canonical edge order. -/
theorem rectangleEdgeBlock_runs (a M : Nat) (left right : List Nat) (out : Word)
    (size : a+2 ≤ M) (lo : ∀ x ∈ left, x ≤ a) (hi : ∀ x ∈ right, x ≤ a+2) :
    ∃ t ≤ 12*out.length+13*((24*M+33)*2+1)+7*((29*M+31)*left.length+1)+
        ((29*M+31)*right.length+1)+4, ∃ q : Store 26,
      rectangleEdgeBlock.Run (rectangleEdgeInput a left right out) t
        (twoStores q (anchorStore [] (a+2)
          ((numericCNFWire ((rectEdges a left right).map (fun e => [e.1,e.2]))).reverse++out))) := by
  let first := [positiveRow a (a+1),positiveRow (a+1) (a+2)]
  let second := left.map (fun x => positiveRow x a)
  let third := right.map (fun x => positiveRow x (a+2))
  let w₁ := (numericCNFWire first).reverse++out
  let w₂ := (numericCNFWire second).reverse++w₁
  let w₃ := (numericCNFWire third).reverse++w₂
  let l := anchorStore (endpoints left) a []
  let r := anchorStore (endpoints right) (a+2) []
  let after := payloadStore 0 (a+2) w₁
  let mid := twoStores after (anchorStore [] a w₂)
  obtain ⟨u,hu,A⟩ := payloadPath_runs 2 a M out size
  rw [rectangleTwoRows] at A
  have A' : payloadPath.Run (payloadStore 2 a out) u after := A
  have B := copyToAnchor 8 after (endpoints left) a
  change (copyForward (rectPath 8) (rectLeft 8) (rectLeft 9)).Run
    (twoStores after l) (6*w₁.length+2) (twoStores after (anchorStore (endpoints left) a w₁)) at B
  obtain ⟨v,hv,C⟩ := emitAnchorEdges_runs left a M w₁ (fun x hx => (lo x hx).trans (by omega)) (by omega)
  have C' : emitAnchorEdges.Run (anchorStore (endpoints left) a w₁) v (anchorStore [] a w₂) := C
  have firstSteps := lift_first_run r (Block.seq_run (lift_first_run l A')
    (Block.seq_run B (lift_next_run after C')))
  have D := copyToAnchor (rectLeft 8) mid (endpoints right) (a+2)
  rw [show mid (rectLeft 8) = w₂ from (twoStores_right after (anchorStore [] a w₂) 8).trans rfl] at D
  obtain ⟨z,hz,E⟩ := emitAnchorEdges_runs right (a+2) M w₂ (fun x hx => (hi x hx).trans size) size
  have E' : emitAnchorEdges.Run (anchorStore (endpoints right) (a+2) w₂) z (anchorStore [] (a+2) w₃) := E
  have wExact : w₃ = (numericCNFWire ((rectEdges a left right).map (fun e => [e.1,e.2]))).reverse++out := by
    rw [rectangleAttachmentRows a left right lo hi]
    simp only [w₃,w₂,w₁,first,second,third,numericCNFWire,List.flatMap_append,
      List.reverse_append,List.append_assoc]
  have all := Block.seq_run firstSteps (Block.seq_run D (lift_next_run mid E'))
  rw [wExact] at all
  have c₁ := grow_on_bank A' 8
  change w₁.length ≤ out.length+u at c₁
  have c₂ := grow_on_bank C' 8
  change w₂.length ≤ w₁.length+v at c₂
  exact ⟨_,by omega,mid,all⟩

#print axioms rectangleEdgeBlock_runs

end WidthPaper.ReductionComplete.Normalize

