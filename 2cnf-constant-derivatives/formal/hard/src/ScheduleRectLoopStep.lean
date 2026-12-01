import ScheduleBitRectAppend
import StackArithmetic

set_option autoImplicit false

namespace WidthPaper.ReductionComplete.Normalize

open FinalHard.Blocks StackWire ReadTwo FinalTail

open private WidthPaper.ReductionComplete.Normalize.endpointWire from ScheduleRectangleEdges

private abbrev tape := WidthPaper.ReductionComplete.Normalize.endpointWire
private abbrev control := firstBanks 12 58
private abbrev selectWork := nextBanks 12 58
private abbrev front := firstBanks 72 40
private abbrev writer := nextBanks 72 40
abbrev rectLoopBank (j : Bank 12) : Bank 114 := front (control j)
private abbrev resultBank : Bank 114 := writer (nextBanks 26 12 8)

def rectLoopStore (n a j : Nat) (markers helpers : List Nat) (edges : Word) : Store 12 :=
  fun k => if k = 0 then marks n else if k = 2 then marks j else if k = 3 then marks a
    else if k = 4 then tape markers else if k = 5 then tape helpers else if k = 8 then edges else []

def rectLoopFrame (s : Store 12) : Store 114 :=
  @twoStores 72 40 (@twoStores 12 58 s (fun _ => [])) (fun _ => [])

def rectWire (a : Nat) (p : List Nat × List Nat) : Word :=
  numericCNFWire ((rectEdges a p.1 p.2).map fun e => [e.1,e.2])

private def retrieveRect : Block 114 := assignBank resultBank (rectLoopBank 8) (rectLoopBank 9)

private def resetRect : Block 114 :=
  (liftBlock writer blankBanks).seq (liftBlock front (liftBlock selectWork blankBanks))

def rectLoopStep (b : Bool) : Block 114 :=
  (appendBitRectAfter (3 : Bank 12) 4 5 2 8 b).seq
    (retrieveRect.seq (resetRect.seq (pushMarks (rectLoopBank 3) 3)))

theorem rectWire_bound (a j M : Nat) (markers helpers : List Nat) (b : Bool)
    (ad : a+2 ≤ M) (jb : j ≤ M) (ml : markers.length ≤ M) (hl : helpers.length ≤ M)
    (mv : ∀ x ∈ markers, x ≤ a) (hv : ∀ x ∈ helpers, x ≤ a+2) :
    (rectWire a (bitRect markers helpers j b)).length ≤ bitRectangleBudget M 0 := by
  let s := rectLoopStore 0 a j markers helpers []
  obtain ⟨u,hu,q,run⟩ := appendBitRectAfter_runs s (3 : Bank 12) 4 5 2 8
    a j M markers helpers b [] rfl rfl rfl rfl rfl ad jb ml hl mv hv
  let p := bitRectEndpointOutput markers helpers j b
  let out := (rectWire a (bitRect markers helpers j b)).reverse
  let z := anchorStore [] (a+2) (out++[])
  have init : rectLoopFrame s resultBank = [] := (twoStores_right _ _ _).trans rfl
  have fin : (@twoStores 72 40 (twoStores s p) (twoStores q z)) resultBank = out++[] :=
    (twoStores_right _ _ _).trans ((twoStores_right _ _ _).trans rfl)
  have growth := grow_on_bank run resultBank
  change ((@twoStores 72 40 (twoStores s p) (twoStores q z)) resultBank).length ≤
    (rectLoopFrame s resultBank).length+u at growth
  rw [fin,init,List.length_nil,Nat.zero_add,List.append_nil,List.length_reverse] at growth
  exact growth.trans hu

def rectLoopStepBudget (M len : Nat) : Nat :=
  let R := bitRectangleBudget M len
  let G := bitRectangleBudget M 0
  R+3*len+6*(G+len)+3+(3*R+1)*42+1+(3*R+1)*60+1+7

set_option maxHeartbeats 2500000 in
/-- One iteration uses bounded scratch, appends the selected rectangle,
and advances the actual anchor by three for the next block. -/
theorem rectLoopStep_runs (n a j M L : Nat) (markers helpers : List Nat) (b : Bool) (edges : Word)
    (ad : a+2 ≤ M) (jb : j ≤ M) (ml : markers.length ≤ M) (hl : helpers.length ≤ M)
    (mv : ∀ x ∈ markers, x ≤ a) (hv : ∀ x ∈ helpers, x ≤ a+2) (length : edges.length ≤ L) :
    ∃ t ≤ rectLoopStepBudget M L,
      (rectLoopStep b).Run (rectLoopFrame (rectLoopStore n a j markers helpers edges)) t
        (rectLoopFrame (rectLoopStore n (a+3) j markers helpers
          ((rectWire a (bitRect markers helpers j b)).reverse++edges))) := by
  let s := rectLoopStore n a j markers helpers edges
  let out := (rectWire a (bitRect markers helpers j b)).reverse++edges
  let next := rectLoopStore n a j markers helpers out
  let p := bitRectEndpointOutput markers helpers j b
  obtain ⟨u,hu,q,A⟩ := appendBitRectAfter_runs s (3 : Bank 12) 4 5 2 8
    a j M markers helpers b edges rfl rfl rfl rfl rfl ad jb ml hl mv hv
  let r := twoStores q (anchorStore [] (a+2) out)
  let full : Store 114 := @twoStores 72 40 (twoStores s p) r
  have read : full resultBank = out :=
    (twoStores_right _ _ _).trans ((twoStores_right _ _ _).trans rfl)
  have old : full (rectLoopBank 8) = edges :=
    (twoStores_left _ _ _).trans ((twoStores_left _ _ _).trans rfl)
  have scratch : full (rectLoopBank 9) = [] :=
    (twoStores_left _ _ _).trans ((twoStores_left _ _ _).trans rfl)
  have B := assignBank_runs resultBank (rectLoopBank 8) (rectLoopBank 9)
    (by decide) (by decide) (by decide) full scratch
  rw [read,old] at B
  have fmt : put s 8 out = next := by
    funext k
    fin_cases k <;> rfl
  change retrieveRect.Run full (3*edges.length+1+(6*out.length+2)) _ at B
  dsimp only [full,rectLoopBank] at B
  rw [twoStores_put_first,twoStores_put_first,fmt] at B
  have psize : boundedStore p u := by
    intro k
    have h := grow_on_bank A (front (selectWork k))
    change (full (front (selectWork k))).length ≤ (rectLoopFrame s (front (selectWork k))).length+u at h
    simp only [full,rectLoopFrame,twoStores_left,twoStores_right,List.length_nil,Nat.zero_add] at h
    exact h
  have rsize : boundedStore r u := by
    intro k
    have h := grow_on_bank A (writer k)
    change (full (writer k)).length ≤ (rectLoopFrame s (writer k)).length+u at h
    simp only [full,rectLoopFrame,twoStores_right,List.length_nil,Nat.zero_add] at h
    exact h
  obtain ⟨v,hv',C⟩ := blankBanks_runs r u rsize
  obtain ⟨w,hw,D⟩ := blankBanks_runs p u psize
  let empty : Store 40 := fun _ => []
  have clearR := lift_next_run (twoStores next p) C
  have clearL := lift_first_run empty (lift_next_run next D)
  have E := pushMarks_run (rectLoopBank 3) 3 (rectLoopFrame next)
  have offset : rectLoopFrame next (rectLoopBank 3) = marks a :=
    (twoStores_left _ _ _).trans ((twoStores_left _ _ _).trans rfl)
  rw [offset,marks_concat,Nat.add_comm 3 a] at E
  have step : put next 3 (marks (a+3)) = rectLoopStore n (a+3) j markers helpers out := by
    funext k
    fin_cases k <;> rfl
  simp only [rectLoopBank,rectLoopFrame,twoStores_put_first,step] at E
  have actual := Block.seq_run A (Block.seq_run B (Block.seq_run (Block.seq_run clearR clearL) E))
  have loc := rectWire_bound a j M markers helpers b ad jb ml hl mv hv
  have outLen : out.length ≤ bitRectangleBudget M 0+L := by
    simp only [out,List.length_append,List.length_reverse]
    omega
  have uL : u ≤ bitRectangleBudget M L := by
    simp only [bitRectangleBudget] at *
    omega
  refine ⟨_,?_,actual⟩
  change v ≤ (3*u+1)*42+1 at hv'
  change w ≤ (3*u+1)*60+1 at hw
  simp only [rectLoopStepBudget,Nat.add_mul,Nat.mul_add] at *
  omega

#print axioms rectWire_bound
#print axioms rectLoopStep_runs

end WidthPaper.ReductionComplete.Normalize
