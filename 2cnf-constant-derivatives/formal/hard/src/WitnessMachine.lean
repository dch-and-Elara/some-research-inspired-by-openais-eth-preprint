import VerifierClock
import Mathlib.Tactic.FinCases

namespace WidthPaper.FinalHard

set_option autoImplicit false

private def slots {α : Type} (a b c : α) : Fin 3 → α
  | ⟨0,_⟩ => a
  | ⟨1,_⟩ => b
  | ⟨_,_⟩ => c

private abbrev keep := slots StackOp.keep .keep .keep

/-- Return a presence bit followed by the exact unpacked witness. The
delimiter can be the first or last input bit. An all-zero word is invalid. -/
def witnessMachine : Machine where
  work := 1
  states := 4
  start := 0
  action p top :=
    match p.val with
    | 0 =>
      match top 0 with
      | some b => some (0,slots .pop .keep (.push b))
      | none => some (1,keep)
    | 1 =>
      match top 2 with
      | some false => some (1,slots .keep .keep .pop)
      | some true => some (2,slots .keep .keep .pop)
      | none => some (3,slots .keep (.push false) .keep)
    | 2 =>
      match top 2 with
      | some b => some (2,slots .keep (.push b) .pop)
      | none => some (3,slots .keep (.push true) .keep)
    | _ => none

private def frame (p : Fin 4) (input output aux : Word) : Frame witnessMachine :=
  ⟨p,slots input output aux⟩

private theorem advance {p q : Fin 4} {a b c : StackOp} {input output aux out : Word} {t : Nat}
    (action : witnessMachine.action p (fun j => ((frame p input output aux).stack j).head?) =
      some (q,slots a b c))
    (later : witnessMachine.Runs (frame q (a.apply input) (b.apply output) (c.apply aux)) t out) :
    witnessMachine.Runs (frame p input output aux) (t+1) out := by
  refine Machine.Runs.next action ?_
  convert later using 1
  congr 1
  funext j
  fin_cases j <;> rfl

private theorem finish (result : Word) :
    witnessMachine.Runs (frame 3 [] result []) 1 result :=
  Machine.Runs.halt rfl

private theorem copyBack (aux acc : Word) :
    witnessMachine.Runs (frame 2 [] acc aux) (aux.length+2) (true :: aux.reverse ++ acc) := by
  induction aux generalizing acc with
  | nil =>
    exact advance (p := 2) (q := 3) (a := .keep) (b := .push true) (c := .keep) rfl (finish _)
  | cons b rest ih =>
    have h := advance (p := 2) (q := 2) (a := .keep) (b := .push b) (c := .pop)
      (input := []) (output := acc) (aux := b :: rest) rfl (ih (b :: acc))
    simpa [List.reverse_cons,List.append_assoc,Nat.add_right_comm] using h

private def decodeReversed (aux : Word) : Word :=
  match aux.dropWhile (! ·) with
  | [] => [false]
  | _ :: rest => true :: rest.reverse

private theorem skim (aux : Word) :
    witnessMachine.Runs (frame 1 [] [] aux) (aux.length+2) (decodeReversed aux) := by
  induction aux with
  | nil =>
    exact advance (p := 1) (q := 3) (a := .keep) (b := .push false) (c := .keep) rfl (finish _)
  | cons b rest ih =>
    cases b
    · have h := advance (p := 1) (q := 1) (a := .keep) (b := .keep) (c := .pop)
        (input := []) (output := []) (aux := false :: rest) rfl ih
      simpa [decodeReversed,List.dropWhile_cons,Nat.add_right_comm] using h
    · have h := advance (p := 1) (q := 2) (a := .keep) (b := .keep) (c := .pop)
        (input := []) (output := []) (aux := true :: rest) rfl (copyBack rest [])
      simpa [decodeReversed,List.dropWhile_cons,Nat.add_right_comm] using h

private theorem reverseInput (input aux : Word) {t : Nat} {out : Word}
    (later : witnessMachine.Runs (frame 1 [] [] (input.reverse ++ aux)) t out) :
    witnessMachine.Runs (frame 0 input [] aux) (t+1+input.length) out := by
  induction input generalizing aux with
  | nil =>
    have h := advance (p := 0) (q := 1) (a := .keep) (b := .keep) (c := .keep)
      (input := []) (output := []) (aux := aux) rfl (by simpa using later)
    simpa using h
  | cons b rest ih =>
    have hs : witnessMachine.Runs (frame 1 [] [] (rest.reverse ++ (b :: aux))) t out := by
      simpa [List.reverse_cons,List.append_assoc] using later
    have h := advance (p := 0) (q := 0) (a := .pop) (b := .keep) (c := .push b)
      (input := b :: rest) (output := []) (aux := aux) rfl (ih (b :: aux) hs)
    simpa [Nat.add_assoc] using h

def witnessOutput (padded : Word) : Word :=
  match unpadWitness padded with
  | none => [false]
  | some w => true :: w

theorem witnessMachine_run (padded : Word) :
    (Program.primitive witnessMachine).Runs padded (2*padded.length+3) (witnessOutput padded) := by
  have hs := reverseInput padded [] (by simpa only [List.append_nil] using skim padded.reverse)
  have hlen : padded.reverse.length + 2 + 1 + padded.length = 2*padded.length+3 := by simp; omega
  rw [hlen] at hs
  have hf : witnessMachine.initial padded = frame 0 padded [] [] := by
    unfold Machine.initial frame
    congr 1
    funext j
    fin_cases j <;> rfl
  have he : witnessOutput padded = decodeReversed padded.reverse := by
    unfold witnessOutput unpadWitness decodeReversed
    cases padded.reverse.dropWhile (! ·) <;> rfl
  exact .primitive (hf.symm ▸ he.symm ▸ hs)

theorem witnessMachine_valid (n : Nat) (w : Word) :
    (Program.primitive witnessMachine).Runs (padWitness n w) (2*(padWitness n w).length+3)
      (true :: w) := by
  simpa [witnessOutput,unpadWitness_padWitness] using witnessMachine_run (padWitness n w)

end WidthPaper.FinalHard

#print axioms WidthPaper.FinalHard.witnessMachine_run
#print axioms WidthPaper.FinalHard.witnessMachine_valid

