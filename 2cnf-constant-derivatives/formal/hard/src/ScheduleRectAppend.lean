import SchedulePullPlan
import SchedulePullBackward
import ScheduleRectangleOutput
import StackArithmetic

set_option autoImplicit false

namespace WidthPaper.ReductionComplete.Normalize

open FinalHard.Blocks StackWire ReadTwo FinalTail

open private WidthPaper.ReductionComplete.Normalize.endpointWire from ScheduleRectangleEdges

private abbrev endpoints := WidthPaper.ReductionComplete.Normalize.endpointWire
private abbrev rectFront := firstBanks 26 12
private abbrev path := rectFront ∘ firstBanks 12 12
private abbrev anchorL := rectFront ∘ nextBanks 12 12
private abbrev anchorR := nextBanks 26 12

private def rectPulls {d : Nat} (start edges : Bank d) : List (BankPull d 40 (anchorR 9)) :=
  [⟨start,path 3,by decide⟩,⟨start,path 4,by decide⟩,⟨edges,path 8,by decide⟩,
    ⟨start,anchorL 4,by decide⟩,⟨start,anchorR 4,by decide⟩]

private def rectAdjust : Block 40 :=
  (pushMarks (path 0) 2).seq ((pushMarks (path 4) 1).seq (pushMarks (anchorR 4) 2))

def appendRectEdges {d : Nat} (start left right edges : Bank d) : Block (d+42) :=
  (pullPlan (anchorR 9) (rectPulls start edges)).seq
    ((pullBackward left (anchorL 0) (anchorL 10) (anchorL 9)).seq
      ((pullBackward right (anchorR 0) (anchorR 10) (anchorR 9)).seq
        (liftBlock (nextBanks d 40) (rectAdjust.seq rectangleEdgeBlock))))

private def loadedRect (a : Nat) (l r old : Word) : Store 40 :=
  fun k => if k = path 3 then marks a else if k = path 4 then marks a
    else if k = path 8 then old else if k = anchorL 4 then marks a
    else if k = anchorR 4 then marks a else if k = anchorL 0 then l
    else if k = anchorR 0 then r else []

private theorem rectAdjust_runs (a : Nat) (left right : List Nat) (old : Word) :
    rectAdjust.Run (loadedRect a (endpoints left) (endpoints right) old) 13
      (rectangleEdgeInput a left right old) := by
  let s := loadedRect a (endpoints left) (endpoints right) old
  let q := put s (path 0) (marks 2)
  let w := put q (path 4) (marks (a+1))
  have A := pushMarks_run (path 0) 2 s
  have B := pushMarks_run (path 4) 1 q
  have C := pushMarks_run (anchorR 4) 2 w
  rw [show s (path 0) = [] from rfl,List.append_nil] at A
  rw [show q (path 4) = marks a from rfl,marks_concat,Nat.add_comm 1 a] at B
  rw [show w (anchorR 4) = marks a from rfl,marks_concat,Nat.add_comm 2 a] at C
  have exact : put w (anchorR 4) (marks (a+2)) = rectangleEdgeInput a left right old := by
    funext k
    fin_cases k <;> rfl
  rw [exact] at C
  exact Block.seq_run A (Block.seq_run B C)

set_option maxHeartbeats 1800000 in
/-- Route the two reverse endpoint tapes into the rectangle writer and
extend the existing physical edge stream by exactly this rectangle. -/
theorem appendRectEdges_runs {d : Nat} (s : Store d) (start left right edges : Bank d)
    (a M : Nat) (ls rs : List Nat) (old : Word)
    (sa : s start = marks a) (sl : s left = (endpoints ls).reverse)
    (sr : s right = (endpoints rs).reverse) (se : s edges = old)
    (size : a+2 ≤ M) (lo : ∀ x ∈ ls, x ≤ a) (hi : ∀ x ∈ rs, x ≤ a+2) :
    ∃ t ≤ 24*a+18*old.length+9*((endpoints ls).length+(endpoints rs).length)+34+
      13*((24*M+33)*2+1)+7*((29*M+31)*ls.length+1)+((29*M+31)*rs.length+1),
      ∃ q : Store 26,
        (appendRectEdges start left right edges).Run (twoStores s (fun _ : Bank 40 => [])) t
          (twoStores s (twoStores q (anchorStore [] (a+2)
            ((numericCNFWire ((rectEdges a ls rs).map (fun e => [e.1,e.2]))).reverse++old)))) := by
  let blank : Store 40 := fun _ => []
  let z := loadedRect a [] [] old
  let l := loadedRect a (endpoints ls) [] old
  let r := loadedRect a (endpoints ls) (endpoints rs) old
  have A := pullPlan_runs (anchorR 9) (rectPulls start edges) s blank rfl
  have form : pulledStore (rectPulls start edges) s blank = z := by
    unfold pulledStore rectPulls
    simp only [List.foldl_cons,List.foldl_nil,sa,se]
    funext k
    fin_cases k <;> first | rfl | exact List.append_nil (marks a) | exact List.append_nil old
  have cost₁ : pullPlanTime (rectPulls start edges) s = 24*a+6*old.length+11 := by
    simp only [pullPlanTime,rectPulls,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,sa,se,marks_len]
    omega
  rw [form,cost₁] at A
  have B := pullBackward_runs left (anchorL 0) (anchorL 10) (anchorL 9) (by decide) (by decide) s z rfl rfl
  have C := pullBackward_runs right (anchorR 0) (anchorR 10) (anchorR 9) (by decide) (by decide) s l rfl rfl
  have bl : put z (anchorL 0) (endpoints ls) = l := by
    funext k
    fin_cases k <;> rfl
  have br : put l (anchorR 0) (endpoints rs) = r := by
    funext k
    fin_cases k <;> rfl
  simp only [sl,sr,List.reverse_reverse,List.length_reverse,show z (anchorL 0) = [] from rfl,
    show l (anchorR 0) = [] from rfl,List.append_nil,bl,br] at B C
  obtain ⟨t,ht,q,last⟩ := rectangleEdgeBlock_runs a M ls rs old size lo hi
  have tail := Block.seq_run (rectAdjust_runs a ls rs old) last
  have D := lift_next_run s tail
  exact ⟨_,by omega,q,Block.seq_run A (Block.seq_run B (Block.seq_run C D))⟩

#print axioms appendRectEdges_runs

end WidthPaper.ReductionComplete.Normalize
