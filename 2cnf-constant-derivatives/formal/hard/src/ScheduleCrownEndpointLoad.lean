import SchedulePullPlan
import ScheduleEndpointRange

set_option autoImplicit false

namespace WidthPaper.ReductionComplete.Normalize

open FinalHard.Blocks StackWire ReadTwo FinalTail

open private WidthPaper.ReductionComplete.Normalize.endpointWire from ScheduleRectangleEdges

private abbrev tape := WidthPaper.ReductionComplete.Normalize.endpointWire

def publicEndpointsAfter {d : Nat} (inputs : Bank d) : Block (d+14) :=
  (pullBank inputs (0 : Bank 12) 9).seq (liftBlock (nextBanks d 12) (endpointRange true))

theorem publicEndpointsAfter_runs {d : Nat} (s : Store d) (inputs : Bank d) (n M : Nat)
    (count : s inputs = marks n) (fit : 3*n ≤ M) :
    ∃ t ≤ (12*M+15)*n+6*n+3,
      (publicEndpointsAfter inputs).Run (twoStores s (fun _ : Bank 12 => [])) t
        (twoStores s (endpointRangeStore 0 (3*n) (tape (publicIds n)).reverse)) := by
  let z : Store 12 := fun _ => []
  have A := pullBank_runs inputs (0 : Bank 12) 9 (by decide) s z rfl
  have f : put z 0 (marks n) = endpointRangeStore n 0 [] := by
    funext j
    fin_cases j <;> rfl
  simp only [count,show z 0 = [] from rfl,List.append_nil,marks_len,f] at A
  obtain ⟨u,hu,B⟩ := endpointPublic_runs n M [] fit
  rw [List.append_nil] at B
  exact ⟨_,by omega,Block.seq_run A (lift_next_run s B)⟩

private def rangePulls {d : Nat} (start count : Bank d) (out : Option (Bank d)) :
    List (BankPull d 12 9) :=
  [⟨start,3,by decide⟩,⟨count,0,by decide⟩] ++
    (out.toList.map fun b => ⟨b,8,by decide⟩)

def consecutiveEndpointsAfter {d : Nat} (start count : Bank d) (out : Option (Bank d)) : Block (d+14) :=
  (pullPlan (9 : Bank 12) (rangePulls start count out)).seq
    (liftBlock (nextBanks d 12) (endpointRange false))

theorem consecutiveEndpointsAfter_runs {d : Nat} (s : Store d) (start count : Bank d)
    (out : Option (Bank d)) (a n M : Nat) (ha : s start = marks a) (hn : s count = marks n)
    (fit : a+n ≤ M) :
    let initial := (out.map s).getD []
    ∃ t ≤ (12*M+15)*n+6*(a+n+initial.length)+8,
      (consecutiveEndpointsAfter start count out).Run (twoStores s (fun _ : Bank 12 => [])) t
        (twoStores s (endpointRangeStore 0 (a+n) ((tape (ids a n)).reverse++initial))) := by
  dsimp only
  let old := (out.map s).getD []
  let z : Store 12 := fun _ => []
  let plan := rangePulls start count out
  have A := pullPlan_runs (9 : Bank 12) plan s z rfl
  have f : pulledStore plan s z = endpointRangeStore n a old := by
    cases out <;>
      simp only [plan,rangePulls,pulledStore,Option.toList_none,Option.toList_some,
        List.append_nil,List.map_cons,List.map_nil,List.cons_append,List.nil_append,List.foldl_cons,
        List.foldl_nil,ha,hn,old,Option.map_none,Option.map_some,Option.getD_none,Option.getD_some] <;>
      funext j <;> fin_cases j <;> first | rfl | exact List.append_nil _
  have budget : pullPlanTime plan s ≤ 6*(a+n+old.length)+7 := by
    cases out <;>
      simp only [plan,rangePulls,pullPlanTime,Option.toList_none,Option.toList_some,List.append_nil,
        List.map_cons,List.map_nil,List.cons_append,List.nil_append,List.sum_cons,List.sum_nil,
        ha,hn,marks_len,old,Option.map_some,Option.map_none,Option.getD_some,Option.getD_none,List.length_nil] <;>
      omega
  rw [f] at A
  obtain ⟨u,hu,B⟩ := endpointConsecutive_runs n a M old fit
  change ∃ t ≤ (12*M+15)*n+6*(a+n+old.length)+8, _
  exact ⟨_,by omega,Block.seq_run A (lift_next_run s B)⟩

def publicPayloadEndpointsAfter {d : Nat} (inputs first count : Bank d) : Block (d+14+14) :=
  let l := firstBanks d 12
  let r := nextBanks d 12
  (liftBlock (firstBanks (d+14) 12) (publicEndpointsAfter inputs)).seq
    (consecutiveEndpointsAfter (l first) (l count) (some (r 8)))

theorem publicPayloadEndpointsAfter_runs {d : Nat} (s : Store d) (inputs first count : Bank d)
    (n a p M : Nat) (hn : s inputs = marks n) (ha : s first = marks a) (hp : s count = marks p)
    (h₁ : 3*n ≤ M) (h₂ : a+p ≤ M) :
    ∃ t ≤ 7*((12*M+15)*n+6*n+3)+(12*M+15)*p+6*M+8,
      (publicPayloadEndpointsAfter inputs first count).Run
        (@twoStores (d+14) 12 (@twoStores d 12 s (fun _ => [])) (fun _ => [])) t
        (@twoStores (d+14) 12 (@twoStores d 12 s (endpointRangeStore 0 (3*n) (tape (publicIds n)).reverse))
          (endpointRangeStore 0 (a+p) (tape (publicIds n++ids a p)).reverse)) := by
  let z := endpointRangeStore 0 (3*n) (tape (publicIds n)).reverse
  obtain ⟨u,hu,A⟩ := publicEndpointsAfter_runs s inputs n M hn h₁
  let l := firstBanks d 12
  let r := nextBanks d 12
  obtain ⟨v,hv,B⟩ := consecutiveEndpointsAfter_runs (@twoStores d 12 s z) (l first) (l count) (some (r 8)) a p M
    ((twoStores_left _ _ _).trans ha) ((twoStores_left _ _ _).trans hp) h₂
  simp only [Option.map_some,Option.getD_some,r,twoStores_right,show z 8 = (tape (publicIds n)).reverse from rfl] at hv B
  have len := grow_on_bank A (r 8)
  simp only [r,twoStores_right,List.length_nil,Nat.zero_add] at len
  change (tape (publicIds n)).reverse.length ≤ u at len
  have eq : (tape (ids a p)).reverse++(tape (publicIds n)).reverse =
      (tape (publicIds n++ids a p)).reverse := by
    simp only [WidthPaper.ReductionComplete.Normalize.endpointWire,List.flatMap_append,List.reverse_append]
  rw [eq] at B
  exact ⟨_,by omega,Block.seq_run (lift_first_run (fun _ : Bank 12 => []) A) B⟩

#print axioms publicEndpointsAfter_runs
#print axioms consecutiveEndpointsAfter_runs
#print axioms publicPayloadEndpointsAfter_runs

end WidthPaper.ReductionComplete.Normalize
