import Encoding
import Mathlib.Tactic.Linarith

namespace WidthPaper.FinalHard

open WidthPaper.Emitter
set_option autoImplicit false

private def slots {α : Type} (a b c d : α) : Fin 4 → α
  | ⟨0,_⟩ => a
  | ⟨1,_⟩ => b
  | ⟨2,_⟩ => c
  | ⟨_,_⟩ => d

private abbrev hold := slots StackOp.keep .keep .keep .keep

/-- An isolated numeral field writer. It divides unary marks in pairs and
emits the low bit before continuing with the quotient. -/
def unaryField : Machine where
  work := 2
  states := 8
  start := 0
  action q top :=
    match q.val with
    | 0 => some (1,slots .keep .keep .keep (.push true))
    | 1 =>
      if (top 0).isSome then some (2,slots .pop .keep .keep .keep)
      else some (3,slots .keep .keep .keep (.push true))
    | 2 =>
      if (top 0).isSome then some (1,slots .pop .keep (.push true) .keep)
      else some (7,slots .keep .keep .keep (.push true))
    | 3 | 7 =>
      let emitBit := slots .keep .keep .keep (.push (q.val == 7))
      if (top 2).isSome then some (4,emitBit) else some (5,emitBit)
    | 4 => if (top 2).isSome then some (4,slots (.push true) .keep .pop .keep)
      else some (1,hold)
    | 5 => some (6,slots .keep .keep .keep (.push false))
    | _ => (top 3).map fun b => (6,slots .keep (.push b) .keep .pop)

private def frame (q : Fin 8) (i o n rev : Word) : Frame unaryField :=
  ⟨q,slots i o n rev⟩

private theorem step {p q : Fin 8} {i o n rev out : Word} {t : Nat} {a b c d : StackOp}
    (h : unaryField.action p (fun j => ((frame p i o n rev).stack j).head?) = some (q,slots a b c d))
    (next : unaryField.Runs (frame q (a.apply i) (b.apply o) (c.apply n) (d.apply rev)) t out) :
    unaryField.Runs (frame p i o n rev) (t+1) out := by
  refine Machine.Runs.next h ?_
  convert next using 1
  congr 1
  funext j
  fin_cases j <;> rfl

private def bits (n : Nat) : Word :=
  let r := decide (n % 2 = 1)
  if h : n/2 = 0 then [r] else r :: bits (n/2)
termination_by n
decreasing_by omega

private theorem digits_core (n f : Nat) (acc : List Char) (hf : n < f) :
    (Nat.toDigitsCore 2 f n acc).map (· == '1') =
      (bits n).reverse ++ acc.map (· == '1') := by
  induction f generalizing n acc with
  | zero => omega
  | succ f ih =>
    have hbit : (Nat.digitChar (n%2) == '1') = decide (n%2=1) := by
      have h : n%2 = 0 ∨ n%2 = 1 := by omega
      rcases h with hh | hh <;> rw [hh] <;> decide
    rw [Nat.toDigitsCore,bits]
    by_cases h : n/2=0
    · simp [h,hbit]
    · simp only [h,if_false]
      rw [ih _ _ (by omega)]
      simp [hbit,List.append_assoc]

private theorem outputMove (rev acc : Word) :
    unaryField.Runs (frame 6 [] acc [] rev) (rev.length+1) (rev.reverse ++ acc) := by
  induction rev generalizing acc with
  | nil => exact Machine.Runs.halt (M := unaryField) (s := frame 6 [] acc [] []) rfl
  | cons b rev ih =>
    have h := step (p := 6) (q := 6) (a := .keep) (b := .push b) (c := .keep)
      (d := .pop) (i := []) (o := acc) (n := []) (rev := b :: rev) rfl (ih (b :: acc))
    simpa [List.reverse_cons,List.append_assoc] using h

private theorem transfer (n a : Nat) (rev : Word) {t : Nat} {out : Word}
    (next : unaryField.Runs (frame 1 (List.replicate (n+a) true) [] [] rev) t out) :
    unaryField.Runs (frame 4 (List.replicate a true) [] (List.replicate n true) rev)
      (t+1+n) out := by
  induction n generalizing a with
  | zero =>
    exact step (p := 4) (q := 1) (a := .keep) (b := .keep) (c := .keep)
      (d := .keep) rfl (by simpa using next)
  | succ n ih =>
    have he : n+(a+1)=n+1+a := by omega
    exact step (p := 4) (q := 4) (a := .push true) (b := .keep) (c := .pop)
      (d := .keep) (i := List.replicate a true) (o := []) (n := List.replicate (n+1) true)
      (rev := rev) rfl (ih (a+1) (by simpa only [he] using next))

private def emitPhase (r : Bool) : Fin 8 := if r then 7 else 3

private theorem halfScan (n a : Nat) (rev : Word) (r : Bool) {t : Nat} {out : Word}
    (next : unaryField.Runs (frame (emitPhase r) [] [] (List.replicate (n+a) true) (true :: rev)) t out) :
    unaryField.Runs (frame 1 (List.replicate (2*n+r.toNat) true) []
      (List.replicate a true) rev) (t+1+(2*n+r.toNat)) out := by
  induction n generalizing a with
  | zero =>
    cases r
    · exact step (p := 1) (q := 3) (a := .keep) (b := .keep) (c := .keep)
        (d := .push true) rfl (by simpa using next)
    · have h := step (p := 2) (q := 7) (a := .keep) (b := .keep) (c := .keep)
        (d := .push true) (i := []) (o := []) (n := List.replicate a true) (rev := rev)
        rfl (by simpa using next)
      have hh := step (p := 1) (q := 2) (a := .pop) (b := .keep) (c := .keep)
        (d := .keep) (i := [true]) (o := []) (n := List.replicate a true) (rev := rev) rfl h
      simpa using hh
  | succ n ih =>
    have ha : n+(a+1) = n+1+a := by omega
    have hn : 2*(n+1)+r.toNat = (2*n+r.toNat)+1+1 := by omega
    rw [hn]
    have h := step (p := 2) (q := 1) (a := .pop) (b := .keep) (c := .push true) (d := .keep)
      (i := List.replicate (2*n+r.toNat+1) true) (o := []) (n := List.replicate a true) (rev := rev)
      rfl (ih (a+1) (by simpa only [ha] using next))
    have hh := step (p := 1) (q := 2) (a := .pop) (b := .keep) (c := .keep) (d := .keep)
      (i := List.replicate (2*n+r.toNat+1+1) true) (o := []) (n := List.replicate a true)
      (rev := rev) rfl h
    simpa [Nat.add_assoc] using hh

private theorem fieldLoop (n : Nat) (rev : Word) :
    ∃ t ≤ 8*(n+1)^2+rev.length,
      unaryField.Runs (frame 1 (List.replicate n true) [] [] rev) t
        (rev.reverse ++ digitWire (bits n) ++ [false]) := by
  induction n using Nat.strong_induction_on generalizing rev with
  | h n ih =>
    let r := decide (n%2=1)
    let a := n/2
    have he : 2*a+r.toNat = n := by
      have hr : r.toNat=n%2 := by
        have hh : n%2 = 0 ∨ n%2 = 1 := by omega
        rcases hh with hh | hh <;> simp [r,hh]
      dsimp [a]
      omega
    have next : ∃ t ≤ 8*(n+1)^2+rev.length-(n+1),
        unaryField.Runs (frame (emitPhase r) [] [] (List.replicate a true) (true :: rev)) t
          (rev.reverse ++ digitWire (bits n) ++ [false]) := by
      by_cases h : a=0
      · have hm := outputMove (false :: r :: true :: rev) []
        have hs := step (p := 5) (q := 6) (a := .keep) (b := .keep) (c := .keep) (d := .push false)
          (i := []) (o := []) (n := []) (rev := r :: true :: rev) rfl hm
        have action : unaryField.action (emitPhase r)
            (fun j => ((frame (emitPhase r) [] [] [] (true :: rev)).stack j).head?) =
            some ((5 : Fin 8),slots StackOp.keep .keep .keep (.push r)) := by
          cases r <;> rfl
        have hb := step action hs
        refine ⟨rev.length+6,by apply Nat.le_sub_of_add_le; nlinarith,?_⟩
        rw [bits]
        simp only [show n/2=0 from h,dif_pos]
        simpa [digitWire,List.reverse_cons,List.append_assoc,h,r,Nat.add_assoc] using hb
      · have small : a < n := by dsimp [a] at *; omega
        obtain ⟨t,ht,hr⟩ := ih a small (r :: true :: rev)
        have moved := transfer a 0 (r :: true :: rev) (by simpa only [Nat.add_zero] using hr)
        have ha : (List.replicate a true).head?.isSome = true := by
          cases eq : a with
          | zero => exact (h eq).elim
          | succ j => rfl
        have action : unaryField.action (emitPhase r)
            (fun j => ((frame (emitPhase r) [] [] (List.replicate a true) (true :: rev)).stack j).head?) =
            some ((4 : Fin 8),slots StackOp.keep .keep .keep (.push r)) := by
          cases r
          all_goals
            change (if (List.replicate a true).head?.isSome then _ else _) = _
            rw [if_pos ha]
            rfl
        have advanced := step action moved
        have hsquares : (a+1)^2 + (n+1) ≤ (n+1)^2 := by
          have hm := Nat.mul_le_mul (show a+1 ≤ n by omega) (show a+1 ≤ n+1 by omega)
          rw [pow_two,pow_two]
          nlinarith
        refine ⟨t+1+a+1,?_,?_⟩
        · apply Nat.le_sub_of_add_le
          simp only [List.length_cons] at ht
          omega
        · rw [bits]
          simp only [show n/2≠0 from h]
          simpa [digitWire,List.reverse_cons,List.append_assoc,r] using advanced
    obtain ⟨t,ht,hr⟩ := next
    have hh := halfScan a 0 rev r (by simpa only [Nat.add_zero] using hr)
    rw [he] at hh
    refine ⟨t+1+n,?_,hh⟩
    have hp : 0 < n+1 := Nat.succ_pos _
    have hpow : n+1 ≤ (n+1)^2 := by
      rw [pow_two]
      exact Nat.le_mul_of_pos_right _ hp
    omega

theorem unaryField_run (n : Nat) :
    ∃ t ≤ 8*(n+1)^2+2,
      (Program.primitive unaryField).Runs (List.replicate n true) t (natField n).wire := by
  obtain ⟨t,ht,hr⟩ := fieldLoop n [true]
  have hh := step (p := 0) (q := 1) (a := .keep) (b := .keep) (c := .keep) (d := .push true)
    (i := List.replicate n true) (o := []) (n := []) (rev := []) rfl hr
  have hw : unaryField.initial (List.replicate n true) = frame 0 (List.replicate n true) [] [] [] := by
    unfold Machine.initial frame
    congr 1
    funext i
    fin_cases i <;> rfl
  have hd : ((Nat.toDigits 2 n).map (· == '1')).reverse = bits n := by
    rw [Nat.toDigits,digits_core n (n+1) [] (by omega)]
    simp
  refine ⟨t+1,by simp at ht; omega,.primitive (hw.symm ▸ ?_)⟩
  simpa [natField,Field.wire,hd] using hh

end WidthPaper.FinalHard

#print axioms WidthPaper.FinalHard.unaryField_run
