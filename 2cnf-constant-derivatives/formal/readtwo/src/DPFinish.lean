import DPBoot

set_option exponentiation.threshold 300
set_option maxRecDepth 5000
set_option maxHeartbeats 2000000

namespace WidthPaper.ReadTwo.Complete

open StackPriceColumns

set_option autoImplicit false

private def lastState (b : Bool) : Fin 792 := if b then 790 else 789

private noncomputable def finishing (target : Bool) (q : Fin 792)
    (old lag : KeyIndex → Word) (o : Word := []) : Frame (dpMachine target) :=
  ⟨q,banks [] o old lag (fun _ => [])⟩

private theorem finish_loop (target : Bool) (xs : Frontier) (cols : List Nat) (q : Fin 792)
    (hq : 788 ≤ q.val ∧ q.val < 791) :
    let old := fun j => cols.map (fun n => column xs n j)
    (dpMachine target).Runs (finishing target q old (fun _ => [false])) (cols.length+2)
      [((cols.getLast?).map (fun n => affordableBit xs n (executableKey target true))).getD (q.val == 790)] := by
  induction cols generalizing q with
  | nil =>
    let b := q.val == 790
    have h : (dpMachine target).action q
        (fun j => (banks [] [] (fun _ => []) (fun _ => [false]) (fun _ => []) j).head?) =
          some ((791 : Fin 792),instructions .keep (.push b)) := by
      have n₀ : q.val ≠ 0 := by omega
      have n₁ : q.val ≠ 1 := by omega
      have n₂ : ¬ q.val < 264 := by omega
      have n₃ : ¬ q.val < 788 := by omega
      have test : ((fun j => (banks ([] : Word) [] (fun _ => []) (fun _ => [false]) (fun _ => []) j).head?)
          (index 0 (outputKey target))).isNone = true := by
        simp [banks,lanes]
      have noneTop : (banks ([] : Word) [] (fun _ => []) (fun _ => [false]) (fun _ => [])
          (index 0 (outputKey target))).head? = none := Option.isNone_iff_eq_none.mp test
      simp only [dpMachine,n₀,n₁,if_false,dif_neg n₂,dif_neg n₃,if_pos hq.2,noneTop,instructions,b]
      by_cases h' : q.val = 790
      · simp [h']
      · rw [decide_eq_false h',beq_eq_false_iff_ne.mpr h']
    have step : StackSteps (dpMachine target) (finishing target q (fun _ => []) (fun _ => [false])) 1
        (finishing target 791 (fun _ => []) (fun _ => [false]) [b]) := by
      apply StackSteps.cons h
      exact (congrArg (fun st : Reg → Word => (⟨(791 : Fin 792),st⟩ : Frame (dpMachine target)))
        (apply_banks [] [] .keep (.push b) _ _ _ _ _ _)).symm ▸ .nil _
    exact step.run (Machine.Runs.halt
      (s := finishing target 791 (fun _ => []) (fun _ => [false]) [b]) rfl)
  | cons n ns ih =>
    let bit := affordableBit xs n (executableKey target true)
    let old := fun j : KeyIndex => ns.map (fun n => column xs n j)
    let ops : Reg → StackOp := banks .keep .keep (fun _ => .pop) (fun _ => .keep) (fun _ => .keep)
    have ht : (banks ([] : Word) [] (fun j => column xs n j :: old j) (fun _ => [false]) (fun _ => [])
        (index 0 (outputKey target))).head? = some bit := by
      simp [banks,lanes,column,outputKey_value,bit]
    have ha : (dpMachine target).action q
        (fun j => (banks [] [] (fun k => column xs n k :: old k) (fun _ => [false]) (fun _ => []) j).head?) =
          some (lastState bit,ops) := by
      have n₀ : q.val ≠ 0 := by omega
      have n₁ : q.val ≠ 1 := by omega
      have n₂ : ¬ q.val < 264 := by omega
      have n₃ : ¬ q.val < 788 := by omega
      simp only [dpMachine,n₀,n₁,if_false,dif_neg n₂,dif_neg n₃,if_pos hq.2,ht,lastState,ops]
    have step : StackSteps (dpMachine target)
        (finishing target q (fun j => column xs n j :: old j) (fun _ => [false])) 1
        (finishing target (lastState bit) old (fun _ => [false])) := by
      apply StackSteps.cons ha
      exact (congrArg (fun st : Reg → Word => (⟨lastState bit,st⟩ : Frame (dpMachine target)))
        (apply_banks [] [] .keep .keep _ _ _ _ _ _)).symm ▸ .nil _
    have hs : 788 ≤ (lastState bit).val ∧ (lastState bit).val < 791 := by cases bit <;> decide
    have run := step.run (ih (lastState bit) hs)
    cases ns with
    | nil =>
      cases e : bit <;> simpa [old,lastState,bit,e] using run
    | cons n' ns => simpa [old,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using run

theorem halt_output (target : Bool) (xs : Frontier) (budget : Nat) :
    (dpMachine target).Runs
      (phaseFrame target (cursor (.inl 0)) [] [] (rowBank xs (budget+1))) (budget+4)
      [affordableBit xs budget (executableKey target true)] := by
  have move : StackSteps (dpMachine target)
      (phaseFrame target (cursor (.inl 0)) [] [] (rowBank xs (budget+1))) 1
      (phaseFrame target 788 [] [] (rowBank xs (budget+1))) := by
    apply dpStep target (a := .keep) (b := .keep)
    rw [read_code_action,keep_instructions]
    rfl
  have run := finish_loop target xs (List.range (budget+1)) 788 (by decide)
  have e : (List.range (budget+1)).getLast? = some budget := by
    rw [List.range_succ]
    simp
  change (dpMachine target).Runs
    (finishing target 788 (fun j => (List.range (budget+1)).map fun n => column xs n j) (fun _ => [false]))
    ((List.range (budget+1)).length+2)
    [(((List.range (budget+1)).getLast?).map (fun n => affordableBit xs n (executableKey target true))).getD false] at run
  rw [e,List.length_range] at run
  have changeFrame : phaseFrame target 788 [] [] (rowBank xs (budget+1)) =
      finishing target 788 (fun j => (List.range (budget+1)).map fun n => column xs n j) (fun _ => [false]) := by
    unfold phaseFrame rowBank finishing
    rw [dataFrame_banks]
    simp only [List.map_map,Function.comp_def]
  rw [changeFrame] at move
  have ans := move.run run
  simpa only [Option.map_some,Option.getD_some,Nat.add_comm 1 (budget+1+2),Nat.add_assoc] using ans

def framedEvents (es : List EventCode) (budget : Nat) : Word :=
  List.replicate budget true ++ false :: eventWord es

theorem dp_program_runs (target : Bool) (es : List EventCode) (budget : Nat) :
    (Program.primitive (dpMachine target)).Runs (framedEvents es budget)
      (budget+2+runCharge es (budget+1)+(budget+4))
      [executableAccept (es.map decodeEvent) target budget] := by
  have init := boot target budget (eventWord es)
  have mid := run_events target es executableInitial (budget+1) []
  simp only [List.append_nil] at mid
  exact .primitive ((init.trans mid).run (halt_output target _ budget))

#print axioms halt_output
#print axioms dp_program_runs

end WidthPaper.ReadTwo.Complete
