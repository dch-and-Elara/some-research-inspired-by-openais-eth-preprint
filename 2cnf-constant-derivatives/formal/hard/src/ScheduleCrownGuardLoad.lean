import ScheduleCrownGuardFields
import SchedulePullPlan

set_option autoImplicit false

namespace WidthPaper.ReductionComplete.Normalize

open FinalHard.Blocks StackWire ReadTwo FinalTail

private def guardPulls {d : Nat} (len start : Bank d) : List (BankPull d 12 9) :=
  [⟨len,0,by decide⟩,⟨start,3,by decide⟩]

def guardFieldsAfter {d : Nat} (len start : Bank d) : Block (d+14) :=
  (pullPlan (9 : Bank 12) (guardPulls len start)).seq (liftBlock (nextBanks d 12) guardFieldLoop)

theorem guardFieldsAfter_runs {d : Nat} (s : Store d) (len start : Bank d) (r a M : Nat)
    (length : s len = marks r) (beginning : s start = marks a) (cap : a+r ≤ M) :
    ∃ t ≤ (8*M+17)*M+6,
      (guardFieldsAfter len start).Run (twoStores s (fun _ : Bank 12 => [])) t
        (twoStores s (guardFieldStore 0 (a+r) (vertexRecords (ids a r)).reverse)) := by
  let z : Store 12 := fun _ => []
  have A := pullPlan_runs (9 : Bank 12) (guardPulls len start) s z rfl
  have fmt : pulledStore (guardPulls len start) s z = guardFieldStore r a [] := by
    simp only [pulledStore,guardPulls,List.foldl_cons,List.foldl_nil,length,beginning,
      show z 0 = [] from rfl,show put z 0 (marks r) 3 = [] from rfl,List.append_nil]
    funext j
    fin_cases j <;> rfl
  have t : pullPlanTime (guardPulls len start) s = 6*(r+a)+5 := by
    simp only [pullPlanTime,guardPulls,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,length,beginning,marks_len]
    omega
  rw [fmt,t] at A
  obtain ⟨u,hu,B⟩ := guardFieldLoop_runs r a M [] cap
  simp only [List.append_nil] at B
  have g := Nat.mul_le_mul_left (8*M+11) (show r ≤ M by omega)
  rw [show (8*M+17)*M = (8*M+11)*M+6*M from by exact Nat.add_mul (8*M+11) 6 M]
  exact ⟨_,by omega,Block.seq_run A (lift_next_run s B)⟩

def pairGuardFieldsAfter {d : Nat} (len start finish : Bank d) : Block (d+14+14) :=
  (liftBlock (firstBanks (d+14) 12) (guardFieldsAfter len start)).seq
    (guardFieldsAfter (firstBanks d 12 len) (firstBanks d 12 finish))

theorem pairGuardFieldsAfter_runs {d : Nat} (s : Store d) (len start finish : Bank d) (r a b M : Nat)
    (length : s len = marks r) (beginning : s start = marks a) (ending : s finish = marks b)
    (cap : a+r ≤ M) (cap' : b+r ≤ M) :
    ∃ t ≤ 2*((8*M+17)*M+6),
      (pairGuardFieldsAfter len start finish).Run
        (@twoStores (d+14) 12 (twoStores s (fun _ : Bank 12 => [])) (fun _ => [])) t
        (@twoStores (d+14) 12 (twoStores s (guardFieldStore 0 (a+r) (vertexRecords (ids a r)).reverse))
          (guardFieldStore 0 (b+r) (vertexRecords (ids b r)).reverse)) := by
  obtain ⟨u,hu,A⟩ := guardFieldsAfter_runs s len start r a M length beginning cap
  let q := twoStores s (guardFieldStore 0 (a+r) (vertexRecords (ids a r)).reverse)
  obtain ⟨v,hv,B⟩ := guardFieldsAfter_runs q (firstBanks d 12 len) (firstBanks d 12 finish) r b M
    ((twoStores_left ..).trans length) ((twoStores_left ..).trans ending) cap'
  exact ⟨u+v,by omega,Block.seq_run (lift_first_run (fun _ : Bank 12 => []) A) B⟩

#print axioms guardFieldsAfter_runs
#print axioms pairGuardFieldsAfter_runs

end WidthPaper.ReductionComplete.Normalize

