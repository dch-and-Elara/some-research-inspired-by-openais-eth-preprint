import DPRunEvents

set_option exponentiation.threshold 300
set_option maxRecDepth 4500
set_option maxHeartbeats 2200000

namespace WidthPaper.ReadTwo.Complete

open StackPriceColumns

set_option autoImplicit false

private theorem initial_column (n : Nat) : column executableInitial n = column executableInitial 0 := by
  funext j
  simp [column,affordableBit,executableInitial]

private theorem all_initial_columns (count : Nat) :
    ((List.range count).map (column executableInitial)) =
      List.replicate count (column executableInitial 0) := by
  have h : (List.range count).map (column executableInitial) =
      (List.range count).map (fun _ => column executableInitial 0) :=
    List.map_congr_left (fun n _ => initial_column n)
  rw [h]
  change (List.range count).map (Function.const Nat (column executableInitial 0)) = _
  rw [List.map_const,List.length_range]

private theorem rows_initial (count : Nat) :
    rowBank executableInitial count =
      banks [] [] (fun j => List.replicate count (column executableInitial 0 j))
        (fun _ => [false]) (fun _ => []) := by
  simp only [rowBank,all_initial_columns,List.map_replicate]

private noncomputable def bootFrame (target : Bool) (q : Fin 792) (i : Word)
    (old lag : KeyIndex → Word) : Frame (dpMachine target) :=
  ⟨q,banks i [] old lag (fun _ => [])⟩

private theorem initial_eq (target : Bool) (input : Word) :
    (dpMachine target).initial input = bootFrame target 0 input (fun _ => []) (fun _ => []) := by
  apply congrArg (fun st : Reg → Word => (⟨(0 : Fin 792),st⟩ : Frame (dpMachine target)))
  funext i
  change (if i.val = 0 then input else []) = banks input [] (fun _ => []) (fun _ => []) (fun _ => []) i
  have e : lanes (fun _ => ([] : Word)) (fun _ => []) (fun _ => []) = (fun _ _ => []) := by
    funext l j
    fin_cases l <;> rfl
  unfold banks bank
  rw [e]
  split <;> simp

private theorem boot_start (target : Bool) (i : Word) :
    StackSteps (dpMachine target)
      (bootFrame target 0 i (fun _ => []) (fun _ => [])) 1
      (bootFrame target 1 i (fun _ => []) (fun _ => [false])) := by
  let ops : Reg → StackOp := banks .keep .keep (fun _ => .keep) (fun _ => .push false) (fun _ => .keep)
  have h : (dpMachine target).action (0 : Fin 792)
      (fun j => (banks i [] (fun _ => []) (fun _ => []) (fun _ => []) j).head?) =
      some ((1 : Fin 792),ops) := rfl
  apply StackSteps.cons h
  exact (congrArg (fun st : Reg → Word => (⟨(1 : Fin 792),st⟩ : Frame (dpMachine target)))
    (apply_banks i [] .keep .keep _ _ _ _ _ _)).symm ▸ .nil _

private theorem boot_bit (target bit : Bool) (i : Word) (old : KeyIndex → Word) :
    StackSteps (dpMachine target)
      (bootFrame target 1 (bit::i) old (fun _ => [false])) 1
      (bootFrame target (if bit then 1 else cursor (.inl 0)) i
        (fun j => column executableInitial 0 j :: old j) (fun _ => [false])) := by
  let q := if bit then (1 : Fin 792) else cursor (.inl 0)
  let ops : Reg → StackOp := banks .pop .keep (fun j => .push (column executableInitial 0 j))
    (fun _ => .keep) (fun _ => .keep)
  have h : (dpMachine target).action (1 : Fin 792)
      (fun j => (banks (bit::i) [] old (fun _ => [false]) (fun _ => []) j).head?) =
      some (q,ops) := by cases bit <;> rfl
  apply StackSteps.cons h
  exact (congrArg (fun st : Reg → Word => (⟨q,st⟩ : Frame (dpMachine target)))
    (apply_banks (bit::i) [] .pop .keep _ _ _ _ _ _)).symm ▸ .nil _

private theorem boot_loop (target : Bool) (n : Nat) (i : Word) (old : KeyIndex → Word) :
    StackSteps (dpMachine target)
      (bootFrame target 1 (List.replicate n true++false::i) old (fun _ => [false]))
      (n+1)
      (bootFrame target (cursor (.inl 0)) i
        (fun j => List.replicate (n+1) (column executableInitial 0 j) ++ old j) (fun _ => [false])) := by
  induction n generalizing old with
  | zero => exact boot_bit target false i old
  | succ n ih =>
    have h := boot_bit target true (List.replicate n true++false::i) old
    have run := h.trans (ih (fun j => column executableInitial 0 j::old j))
    have inputEq : true::(List.replicate n true++false::i) = List.replicate (n+1) true++false::i := by
      rw [List.replicate_succ]
      rfl
    rw [inputEq] at run
    have rowEq (b : Bool) (rest : Word) :
        List.replicate (n+1) b++b::rest = List.replicate (n+1+1) b++rest := by
      simp only [List.replicate_succ',List.append_assoc,List.singleton_append]
      rfl
    simpa only [rowEq,Nat.add_comm 1 (n+1),Nat.add_assoc] using run

theorem boot (target : Bool) (n : Nat) (i : Word) :
    let input := List.replicate n true++false::i
    StackSteps (dpMachine target) ((dpMachine target).initial input) (n+2)
      (phaseFrame target (cursor (.inl 0)) i [] (rowBank executableInitial (n+1))) := by
  let input := List.replicate n true++false::i
  change StackSteps (dpMachine target) ((dpMachine target).initial input) (n+2) _
  rw [initial_eq]
  have run := (boot_start target input).trans (boot_loop target n i (fun _ => []))
  have eq : phaseFrame target (cursor (.inl 0)) i [] (rowBank executableInitial (n+1)) =
      bootFrame target (cursor (.inl 0)) i
        (fun j => List.replicate (n+1) (column executableInitial 0 j)) (fun _ => [false]) := by
    unfold phaseFrame bootFrame
    rw [rows_initial,dataFrame_banks]
  rw [eq]
  simpa only [List.append_nil,Nat.add_comm 1 (n+1),Nat.add_assoc] using run

#print axioms boot
end WidthPaper.ReadTwo.Complete
