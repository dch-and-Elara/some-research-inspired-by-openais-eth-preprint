import SchedulePullPlan

set_option autoImplicit false

namespace WidthPaper.ReductionComplete.Normalize

open FinalHard.Blocks StackWire ReadTwo

def countSumStore (n : Nat) : Store 0 :=
  fun j => if j = 0 then marks n else []

def sumBankCounts {d : Nat} (js : List (Bank d)) : Block (d+2) :=
  pullPlan (1 : Bank 0) (js.map fun j => ⟨j,0,by decide⟩)

private theorem sumBankCounts_aux {d : Nat} (js : List (Bank d)) (s : Store d) (n : Nat)
    (well : ∀ j ∈ js, s j = marks (s j).length) :
    (sumBankCounts js).Run (twoStores s (countSumStore n))
      ((js.map (fun j => 6*(s j).length+2)).sum+1)
      (twoStores s (countSumStore (n+(js.map fun j => (s j).length).sum))) := by
  induction js generalizing n with
  | nil => simpa only [sumBankCounts,List.map_nil,List.sum_nil,Nat.zero_add,Nat.add_zero,pullPlan,List.foldr_nil]
      using (Block.skip_run (twoStores s (countSumStore n)))
  | cons j js ih =>
    let m := (s j).length
    have A := pullBank_runs j (0 : Bank 0) 1 (by decide) s (countSumStore n) rfl
    have form : put (countSumStore n) 0 (s j++countSumStore n 0) = countSumStore (n+m) := by
      rw [well j List.mem_cons_self,show countSumStore n 0 = marks n from rfl,marks_concat,Nat.add_comm m n]
      funext k
      fin_cases k <;> rfl
    rw [form] at A
    have B := ih (n+m) (fun i hi => well i (List.mem_cons_of_mem _ hi))
    simpa only [sumBankCounts,List.map_cons,List.sum_cons,pullPlan,List.foldr_cons,m,Nat.add_assoc] using
      Block.seq_run A B

theorem sumBankCounts_runs {d : Nat} (js : List (Bank d)) (s : Store d) (M : Nat)
    (well : ∀ j ∈ js, s j = marks (s j).length) (cap : ∀ j ∈ js, (s j).length ≤ M) :
    ∃ t ≤ (6*M+2)*js.length+1,
      (sumBankCounts js).Run (twoStores s (fun _ : Bank 0 => [])) t
        (twoStores s (countSumStore ((js.map fun j => (s j).length).sum))) := by
  have run := sumBankCounts_aux js s 0 well
  have z : countSumStore 0 = fun _ => [] := by funext j; fin_cases j <;> rfl
  rw [z,Nat.zero_add] at run
  refine ⟨_,?_,run⟩
  have tc : (js.map (fun j => 6*(s j).length+2)).sum ≤ (6*M+2)*js.length := by
    clear run well
    induction js with
    | nil => exact Nat.zero_le _
    | cons j js ih =>
      have x := cap j List.mem_cons_self
      have y := ih (fun j hj => cap _ (List.mem_cons_of_mem _ hj))
      simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.mul_succ]
      omega
  omega

#print axioms sumBankCounts_runs

end WidthPaper.ReductionComplete.Normalize

