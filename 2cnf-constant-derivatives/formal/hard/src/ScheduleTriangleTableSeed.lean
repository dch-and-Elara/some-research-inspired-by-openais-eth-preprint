import ScheduleTriangleTableExact
import StackArithmetic

set_option autoImplicit false

namespace WidthPaper.ReductionComplete.Normalize

open FinalHard.Blocks StackWire ReadTwo

def fillTriangleEventCount : Block 12 :=
  Block.loop (nonempty 11)
    ((changeOne 11 .pop).seq ((changeOne 11 .pop).seq ((changeOne 11 .pop).seq
      ((changeOne 0 (.push true)).seq (changeOne 2 (.push true))))))

private def withEventCount (s : Store 12) (left count : Nat) : Store 12 :=
  put (put (put s 11 (marks (3*left))) 0 (marks count)) 2 (marks count)

private theorem eventCountStep_runs (s : Store 12) (left count : Nat) :
    ((changeOne (11 : Bank 12) .pop).seq ((changeOne 11 .pop).seq ((changeOne 11 .pop).seq
      ((changeOne 0 (.push true)).seq (changeOne 2 (.push true)))))).Run
      (withEventCount s (left+1) count) 10 (withEventCount s left (count+1)) := by
  let p := withEventCount s (left+1) count
  let q := put p 11 (marks (3*left+2))
  let r := put q 11 (marks (3*left+1))
  let u := put r 11 (marks (3*left))
  let v := put u 0 (marks (count+1))
  have A : (changeOne (11 : Bank 12) .pop).Run p 2 q := changeOne_run ..
  have B : (changeOne (11 : Bank 12) .pop).Run q 2 r := changeOne_run ..
  have C : (changeOne (11 : Bank 12) .pop).Run r 2 u := changeOne_run ..
  have D : (changeOne (0 : Bank 12) (.push true)).Run u 2 v := changeOne_run ..
  have E := changeOne_run (2 : Bank 12) (.push true) v
  have fmt : put v 2 (StackOp.apply (.push true) (v 2)) = withEventCount s left (count+1) := by
    funext j
    fin_cases j <;> rfl
  rw [fmt] at E
  exact Block.seq_run A (Block.seq_run B (Block.seq_run C (Block.seq_run D E)))

theorem fillTriangleEventCount_runs (s : Store 12) (left count : Nat) :
    fillTriangleEventCount.Run (withEventCount s left count) (11*left+1) (withEventCount s 0 (count+left)) := by
  induction left generalizing count with
  | zero =>
    have off : nonempty 11 (tops (withEventCount s 0 count)) = false := rfl
    exact Block.loop_done off
  | succ k ih =>
    have on : nonempty 11 (tops (withEventCount s (k+1) count)) = true := rfl
    have h := Block.loop_step on (eventCountStep_runs s k count) (ih (count+1))
    rw [show count+1+k = count+(k+1) by omega] at h
    exact (show 10+(11*k+1)+1 = 11*(k+1)+1 by omega) ▸ h

private def tableStart {d : Nat} (base raw wires guards lhs rhs : Bank d) : List (BankPull d 12 9) :=
  [⟨base,11,by decide⟩,⟨raw,1,by decide⟩,⟨wires,3,by decide⟩,
   ⟨guards,5,by decide⟩,⟨lhs,6,by decide⟩,⟨rhs,7,by decide⟩]

private def separateClauseCount : Block 12 := (copyForward 3 11 9).seq (subtract 2 11)

def triangleTableSeed {d : Nat} (base raw wires guards lhs rhs : Bank d) : Block (d+14) :=
  (pullPlan (9 : Bank 12) (tableStart base raw wires guards lhs rhs)).seq
    (liftBlock (nextBanks d 12) (fillTriangleEventCount.seq separateClauseCount))

theorem triangleTableSeed_runs {d : Nat} (s : Store d) (base raw wires guards lhs rhs : Bank d)
    (F : Emitter.RawCNF) (w M : Nat) (l r : List Nat)
    (baseRead : s base = marks (3*(F.length+w))) (rawRead : s raw = (numericCNFWire F).reverse)
    (wiresRead : s wires = marks w) (guardsRead : s guards = marks l.length)
    (lhsRead : s lhs = (vertexRecords l).reverse) (rhsRead : s rhs = (vertexRecords r).reverse)
    (bound : TriangleTableBounds F w M l r) (events : F.length+w ≤ M) :
    ∃ t ≤ 68*M+17,
      (triangleTableSeed base raw wires guards lhs rhs).Run (twoStores s (fun _ : Bank 12 => [])) t
        (twoStores s (triangleTableStore F w (F.length+w) 0 l r [])) := by
  let empty : Store 12 := fun _ => []
  let count := F.length+w
  let q := triangleTableStore F w 0 0 l r []
  let done := withEventCount q 0 count
  let tmp := put done 11 (marks w)
  have A := pullPlan_runs (9 : Bank 12) (tableStart base raw wires guards lhs rhs) s empty rfl
  have f : pulledStore (tableStart base raw wires guards lhs rhs) s empty = withEventCount q count 0 := by
    simp only [pulledStore,tableStart,List.foldl_cons,List.foldl_nil,baseRead,rawRead,wiresRead,
      guardsRead,lhsRead,rhsRead]
    funext j
    fin_cases j <;> first | rfl | (simp [empty,put]; rfl)
  rw [f] at A
  have B := fillTriangleEventCount_runs q count 0
  simp only [Nat.zero_add] at B
  have C := copyForward_runs (3 : Bank 12) 11 9 (by decide) (by decide) (by decide) done rfl
  rw [show done 3 = marks w from rfl,show done 11 = [] from rfl,List.append_nil,marks_len] at C
  have D := subtract_run (a := (2 : Bank 12)) (b := 11) (by decide) tmp count w rfl rfl
  have d' : put (put tmp 2 (marks (count-w))) 11 [] = triangleTableStore F w count 0 l r [] := by
    rw [show count-w = F.length from Nat.add_sub_cancel _ _]
    funext j
    fin_cases j <;> rfl
  rw [d'] at D
  have load := show pullPlanTime (tableStart base raw wires guards lhs rhs) s ≤ 48*M+13 by
    simp only [pullPlanTime,tableStart,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,baseRead,rawRead,wiresRead,
      guardsRead,lhsRead,rhsRead,marks_len,List.length_reverse]
    have a := bound.raw
    have b := bound.wires
    have c := bound.guards
    have e := bound.left
    have f := bound.right
    omega
  have wc := bound.wires
  exact ⟨_,by omega,Block.seq_run A (lift_next_run s (Block.seq_run B (Block.seq_run C D)))⟩

#print axioms fillTriangleEventCount_runs
#print axioms triangleTableSeed_runs

end WidthPaper.ReductionComplete.Normalize

