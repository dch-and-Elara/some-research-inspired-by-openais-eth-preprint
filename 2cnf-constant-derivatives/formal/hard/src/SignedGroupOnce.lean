import SignedInnerCopyLoop
import Mathlib.Data.List.OfFn

set_option autoImplicit false

namespace WidthPaper.ReductionComplete.Normalize

open FinalHard.Blocks StackWire ReadTwo SignedLift CNFLayout

open private WidthPaper.ReductionComplete.Normalize.exitPlan from SignedExitCarry
open private WidthPaper.ReductionComplete.Normalize.groupFrame from SignedInnerCopyLoop

theorem numbering_scalar {N L : Nat} (v : Fin N) (j : Fin (L+1)) :
    (numbering N L ⟨v,j⟩).val = v.val*(L+1)+j.val := by
  change j.val+(L+1)*v.val=v.val*(L+1)+j.val
  rw [Nat.mul_comm (L+1) v.val,Nat.add_comm]

def scheduleGroups {N L T : Nat} (W : Walk (Fin N) L T) : List (List NumericInterval) :=
  (List.finRange N).map (originalGroupIntervals W)

theorem scheduleGroups_flatten {N L T : Nat} (W : Walk (Fin N) L T) :
    (scheduleGroups W).flatten=scheduleIntervals W := by
  simp only [scheduleGroups,scheduleIntervals,List.finRange,List.map_ofFn]
  rw [List.ofFn_mul]
  apply congrArg List.flatten
  apply congrArg List.ofFn
  funext v
  simp only [Function.comp_apply,originalGroupIntervals,List.finRange,List.map_ofFn]
  apply congrArg List.ofFn
  funext j
  have same : (⟨v.val*(L+1)+j.val,by
    have p : v.val*(L+1)+j.val<(v.val+1)*(L+1) := by
      rw [Nat.succ_mul]; exact Nat.add_lt_add_left j.isLt _
    exact p.trans_le (Nat.mul_le_mul_right _ v.isLt)⟩ : Fin (N*(L+1)))=numbering N L ⟨v,j⟩ :=
    Fin.ext (numbering_scalar v j).symm
  change timedIntervalRow W ⟨v,j⟩ =
    timedIntervalRow W ((numbering N L).symm ⟨v.val*(L+1)+j.val,_⟩)
  rw [same,Equiv.symm_apply_apply]

def groupClosingCost (s : Store 30) (old : PathInstance) (path : old.ValidPath) (L v : Nat) : Nat :=
  let U := old.bags.length+((oldSorted old path).length+2)+(old.n*(L+1)+1)
  callBound 86 (pullPlanTime (WidthPaper.ReductionComplete.Normalize.exitPlan (compactClock 13) 28 4) s+
    (oldWindowCarryCost (numericBags old) v old.n+6*(oldSorted old path).length+4+tickAfterBudget U U U U U))

def nativeGroupOnce : Block 118 :=
  (exitClockAfter true (compactClock 13) 28 4 16).seq
    ((placeCompactLocal (copyForward 3 14 9)).seq
      (nativeGroupInner.seq (placeCompactLocal ((clearFields [13,16]).seq (changeOne 11 (.push true))))))

private theorem groupPrefix_zero (s : Store 30) (xs : List NumericInterval) (n base remaining : Nat)
    (p12 : s 12=marks remaining) (p15 : s 15=marks base) (p22 : s 22=marks n) :
    groupPrefixStore s xs n base remaining 0=s := by
  funext j
  fin_cases j <;> simp [groupPrefixStore,intervalTable,tapeEventFields,vertexRecords,scalarStream,p12,p15,p22]

def groupOnceCost (closeCost rowBound B closeTick : Nat) : Nat :=
  closeCost+(6*B+2)+((rowBound+4+5)*B+1)+((3*(B+closeTick)+1)*2+1)+2

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
theorem nativeGroupOnce_runs (s : Store 30) (old : PathInstance) (path : old.ValidPath)
    (unit : old.UnitFree) {L S Δ : Nat}
    (hS : 2 ≤ S) (fit : ∀ v, degree (oldSorted old path) v ≤ Δ) (size : L+1=block S Δ)
    (v : Fin old.n) (src : CompactInputs s old path L S) (rv : s 11=marks v.val)
    (n remaining : Nat) (hrem : L+1  ≤  remaining)
    (read12 : s 12=marks remaining) (read15 : s 15=marks (v.val*(L+1))) (read22 : s 22=marks n)
    (blank : ∀ j ∈ ([9,13,14,16,17,18,19,27] : List (Bank 30)), s j=[])
    (cap rowBound : Nat)
    (clockCap : ∀ (q : Store 30) (slot : Bank 30) (j' : Fin (L+1)), CompactInputs q old path L S →
      q 11=marks v.val → q slot=marks j'.val →
      compactEnterBudget q slot old path (L+1) v.val j'.val (deadline hS fit size v j') ≤ cap)
    (capRow : ∀ j : Fin (L+1),
        intervalBoundCost cap j.val (L+1) (closeTick (L:=L) (compactHosts old path unit) v).val+
          intervalBytesCost (timedIntervalRow (timedWalk hS fit size (compactHosts old path unit)) ⟨v,j⟩)
            (old.bags.length*((oldSorted old path).length+2)*(old.n*(L+1)+1))  ≤  rowBound) :
    let H := hostsFromOldBags (oldEdges old) (oldBagsOf old) (oldBagsOf_cover old path)
      (oldEdges_loopless old unit)
    let W := timedWalk hS fit size H
    let xs := originalGroupIntervals W v
    ∃ t  ≤  groupOnceCost (groupClosingCost s old path L v.val) rowBound (L+1) (W.close v).val,
      nativeGroupOnce.Run (twoStores s (emptyStore 86)) t
        (twoStores (put (groupPrefixStore s xs n (v.val*(L+1)) remaining (L+1)) 11 (marks (v.val+1)))
          (emptyStore 86)) := by
  dsimp only
  let H := hostsFromOldBags (oldEdges old) (oldBagsOf old) (oldBagsOf_cover old path)
    (oldEdges_loopless old unit)
  let W := timedWalk hS fit size H
  let xs := originalGroupIntervals W v
  let B := L+1
  let base := v.val*B
  let last := (W.close v).val
  let p := put s 16 (marks last)
  let fin := groupPrefixStore s xs n base remaining B
  let q := groupPrefixStore p xs n base remaining B
  let q' := put (put q 13 (marks B)) 14 []
  obtain ⟨a,ha,A⟩ := closingClockAfter_runs s (compactClock 13) 28 4 16 old path unit v L
    src.bags rv src.count src.place src.micro src.all
  rw [blank 16 (by decide),List.append_nil] at A
  have hA : a ≤ groupClosingCost s old path L v.val := ha
  have kp (i : Bank 30) (i16 : i≠16) : p i=s i := put_other _ i16 _
  have ps : CompactInputs p old path L S := src.put 16 _ (by decide)
  have input (i : Bank 30) (h : i≠16) (w : i ∈ ([9,13,14,16,17,18,19,27] : List (Bank 30))) : p i=[] :=
    (kp i h).trans (blank i w)
  have p13 : p 13=[] := input 13 (by decide) (by decide)
  have p14 : p 14=[] := input 14 (by decide) (by decide)
  have init := copyForward_runs (3 : Bank 30) 14 9 (by decide) (by decide) (by decide)
    p (input 9 (by decide) (by decide))
  rw [ps.size,p14,marks_len,List.append_nil] at init
  obtain ⟨b,hb,R⟩ := nativeGroupInner_runs p old path unit hS fit size v ps
    ((kp 11 (by decide)).trans rv) n remaining hrem
    (input 17 (by decide) (by decide)) (input 18 (by decide) (by decide))
    (input 19 (by decide) (by decide)) (input 27 (by decide) (by decide)) (input 9 (by decide) (by decide))
    (put_here ..) cap rowBound clockCap capRow
  try dsimp only at R hb
  rw [WidthPaper.ReductionComplete.Normalize.groupFrame,WidthPaper.ReductionComplete.Normalize.groupFrame] at R
  have eq0 := groupPrefix_zero p xs n base remaining ((kp 12 (by decide)).trans read12)
    ((kp 15 (by decide)).trans read15) ((kp 22 (by decide)).trans read22)
  have initSlot : put p 13 (marks 0)=p := by rw [show marks 0=[] from rfl,← p13,put_same]
  rw [eq0,initSlot] at R
  have caps : ∀ j ∈ ([13,16] : List (Bank 30)), (q' j).length ≤ B+last := by
    intro j jh
    simp only [List.mem_cons,List.not_mem_nil,or_false] at jh
    rcases jh with rfl|rfl
    · have read : q' 13=marks B := (put_other _ (by decide) _).trans (put_here ..)
      rw [read,marks_len]; omega
    · have read : q' 16=marks last := by
        exact (put_other _ (by decide) _).trans ((put_other _ (by decide) _).trans
          ((show q 16=p 16 from rfl).trans (put_here ..)))
      rw [read,marks_len]; omega
  obtain ⟨c,hc,C⟩ := clearFields_runs [13,16] q' (B+last) caps
  have reset : clearedFields q' [13,16]=fin := by
    funext i
    fin_cases i <;> simp [clearedFields,q',q,fin,groupPrefixStore,p,put,
      blank 13 (by decide),blank 14 (by decide),blank 16 (by decide)]
  rw [reset] at C
  have upd := changeOne_run (11 : Bank 30) (.push true) fin
  have finalRead : fin 11=marks v.val := by
    change s 11=marks v.val
    exact rv
  rw [finalRead,show StackOp.apply (.push true) (marks v.val)=marks (v.val+1) from rfl] at upd
  have final := Block.seq_run A (Block.seq_run (placeCompactLocal_runs init)
    (Block.seq_run R (placeCompactLocal_runs (Block.seq_run C upd))))
  refine ⟨a+((6*B+2)+(b+(c+2))),?_,final⟩
  change _ ≤ groupOnceCost (groupClosingCost s old path L v.val) rowBound B last
  have hb' : b ≤ (rowBound+4+5)*B+1 := hb
  change c ≤ (3*(B+last)+1)*2+1 at hc
  unfold groupOnceCost
  omega

#print axioms scheduleGroups_flatten
#print axioms nativeGroupOnce_runs
end WidthPaper.ReductionComplete.Normalize
