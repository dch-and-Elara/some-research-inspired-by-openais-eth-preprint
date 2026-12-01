import ScheduleWireBagLoop
import SchedulePullPlan
import Mathlib.Data.List.Sort

set_option autoImplicit false

namespace WidthPaper.ReductionComplete.Normalize

open ReadTwo FinalHard.Blocks StackWire FinalTail

def clauseTriangleVertices (w t rows : Nat) : List Nat :=
  if t < rows then [3*(w+t),3*(w+t)+1,3*(w+t)+2] else []

theorem numericTriangleBag_split (F : Emitter.RawCNF) (w t : Nat) :
    numericTriangleBag w t F =
      selectedWireVertices F t 0 w++clauseTriangleVertices w t F.length := by
  unfold numericTriangleBag triangleBagBlocks
  rw [List.range_add,List.filter_append,List.flatMap_append]
  have wire : (List.range w).filter (fun i => if i < w then wireBagTest F i t else i-w == t) =
      (ids 0 w).filter (fun i => wireBagTest F i t) := by
    rw [show ids 0 w = List.range w by simp [ids]]
    apply List.filter_congr
    intro i hi
    rw [if_pos (List.mem_range.mp hi)]
  rw [wire]
  change selectedWireVertices F t 0 w++_ = _
  congr 1
  have clause : ((List.range F.length).map (w+·)).filter
      (fun i => if i < w then wireBagTest F i t else i-w == t) =
      ((List.range F.length).filter (fun j => j == t)).map (w+·) := by
    rw [List.filter_map]
    apply congrArg (List.map (w+·))
    apply List.filter_congr
    intro j _
    dsimp only [Function.comp_apply]
    rw [if_neg (by omega),Nat.add_sub_cancel_left]
  rw [clause]
  by_cases ht : t < F.length
  · have p : (List.range F.length).filter (fun j => j == t) = [t] := by
      apply List.Perm.eq_singleton
      apply (List.perm_ext_iff_of_nodup (List.nodup_range.filter _) (by simp)).mpr
      intro j
      simp only [List.mem_filter,List.mem_range,beq_iff_eq,List.mem_singleton]
      exact ⟨And.right,fun h => ⟨h.symm ▸ ht,h⟩⟩
    simp [p,clauseTriangleVertices,ht]
  · have p : (List.range F.length).filter (fun j => j == t) = [] := by
      rw [List.filter_eq_nil_iff]
      intro j hj
      have jlt := List.mem_range.mp hj
      simp only [beq_iff_eq]
      omega
    simp [p,clauseTriangleVertices,ht]

open private WidthPaper.ReductionComplete.Normalize.wireBagControl from ScheduleWireBagLoop

abbrev eventControl := firstBanks 12 58
abbrev eventScan := firstBanks 72 12
abbrev eventOutput := nextBanks 72 12

private def eventPulls : List (BankPull 72 12 9) :=
  [⟨eventControl 3,3,by decide⟩,⟨eventControl 4,3,by decide⟩,
   ⟨eventControl 7,4,by decide⟩,⟨eventControl 8,8,by decide⟩]

def loadEventClause : Block 86 := pullPlan (9 : Bank 12) eventPulls

theorem loadEventClause_runs (F : Emitter.RawCNF) (w t n : Nat) (out : Word) :
    let old := twoStores (WidthPaper.ReductionComplete.Normalize.wireBagControl F 0 w t n out)
      (fun _ : Bank 58 => [])
    loadEventClause.Run (twoStores old (fun _ : Bank 12 => []))
      (6*(w+t+n+out.length)+9)
      (twoStores old (triangleBagFieldStore (w+t) n out)) := by
  dsimp only
  let s := twoStores (WidthPaper.ReductionComplete.Normalize.wireBagControl F 0 w t n out)
    (fun _ : Bank 58 => [])
  let z : Store 12 := fun _ => []
  have A := pullPlan_runs (9 : Bank 12) eventPulls s z rfl
  have W : s (eventControl 3) = marks w := rfl
  have T : s (eventControl 4) = marks t := rfl
  have V : s (eventControl 7) = marks n := rfl
  have O : s (eventControl 8) = out := rfl
  have fmt : pulledStore eventPulls s z = triangleBagFieldStore (w+t) n out := by
    simp only [pulledStore,eventPulls,List.foldl_cons,List.foldl_nil,W,T,V,O,put_here,
      show z 3 = [] from rfl,List.append_nil,marks_concat,Nat.add_comm t w]
    funext j
    fin_cases j <;> first | rfl | exact List.append_nil _
  have time : pullPlanTime eventPulls s = 6*(w+t+n+out.length)+9 := by
    simp only [pullPlanTime,eventPulls,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,W,T,V,O,marks_len]
    omega
  rwa [fmt,time] at A

#print axioms numericTriangleBag_split
#print axioms loadEventClause_runs

end WidthPaper.ReductionComplete.Normalize

