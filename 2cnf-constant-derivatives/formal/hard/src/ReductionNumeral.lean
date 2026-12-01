import EasyReader
import BinarySAT

set_option autoImplicit false

namespace WidthPaper.ReductionComplete

open Emitter

/-- A canonical numeral has a nonempty payload. A leading zero is
permitted only for the one-bit representation of zero. -/
def canonicalDigits (bits : Word) : Bool :=
  match bits with
  | [] => false
  | [false] => true
  | b :: _ => b

def checkedNumeral (w : Word) : Option (Word × Word) := do
  let (n,rest) ← readPrefixLength w
  let ds := rest.take n
  if n ≤ rest.length && canonicalDigits ds then some (ds, rest.drop n) else none

theorem checkedNumeral_frame (ds tail : Word) :
    checkedNumeral (List.replicate ds.length true ++ false :: ds ++ tail) =
      if canonicalDigits ds then some (ds,tail) else none := by
  unfold checkedNumeral
  rw [show List.replicate ds.length true ++ false :: ds ++ tail =
      List.replicate ds.length true ++ false :: (ds ++ tail) by simp [List.append_assoc]]
  simp [readPrefixLength_encoded]

/-- This is a primitive scan of the canonical numeral frame. It uses a
unary counter for the physical digit length, never for the header value. -/
def numeralScanner : Machine where
  work := 2
  states := 10
  start := 0
  action q top :=
    let op (src cnt : StackOp) : Fin 4 → StackOp := fun i =>
      if i.val = 0 then src else if i.val = 2 then cnt else .keep
    let scan := some ((8 : Fin 10),op .keep .keep)
    let fail := some ((9 : Fin 10),op .keep .keep)
    match q.val with
    | 0 =>
      if top 0 = some true then some (1,op .pop (.push true)) else fail
    | 1 =>
      match top 0 with
      | some true => some (1,op .pop (.push true))
      | some false => some (2,op .pop .keep)
      | none => fail
    | 2 =>
      match top 0 with
      | some true => some (4,op .pop .pop)
      | some false => some (3,op .pop .pop)
      | none => fail
    | 3 => if (top 2).isNone then scan else fail
    | 4 =>
      match top 2,top 0 with
      | none,_ => scan
      | some _,some _ => some (4,op .pop .pop)
      | _,_ => fail
    | 8 => some (7,fun i => if i.val = 1 then .push true else .keep)
    | 9 => some (7,fun i => if i.val = 1 then .push false else .keep)
    | _ => none

private def scanFrame (q : Fin 10) (input count out : Word) : Frame numeralScanner :=
  ⟨q,fun i => if i.val = 0 then input else if i.val = 1 then out else if i.val = 2 then count else []⟩

private theorem action_step {q q' : Fin 10} {i c o i' c' o' : Word}
    {ops : Fin 4 → StackOp} {t : Nat} {y : Word}
    (act : numeralScanner.action q (fun j => ((scanFrame q i c o).stack j).head?) = some (q',ops))
    (hi : (ops 0).apply i = i') (hc : (ops 2).apply c = c') (ho : (ops 1).apply o = o')
    (hz : (ops 3).apply [] = []) (later : numeralScanner.Runs (scanFrame q' i' c' o') t y) :
    numeralScanner.Runs (scanFrame q i c o) (t+1) y := by
  apply Machine.Runs.next act
  have eq : (⟨q',fun j => (ops j).apply ((scanFrame q i c o).stack j)⟩ : Frame numeralScanner) =
      scanFrame q' i' c' o' := by
    congr 1
    funext j
    fin_cases j
    · exact hi
    · exact ho
    · exact hc
    · exact hz
  rwa [eq]

private theorem halt_scan (i c : Word) (b : Bool) :
    numeralScanner.Runs (scanFrame (if b then 8 else 9) i c []) 2 [b] := by
  cases b
  · exact action_step (q' := 7) rfl rfl rfl rfl rfl (.halt rfl)
  · exact action_step (q' := 7) rfl rfl rfl rfl rfl (.halt rfl)

private theorem digits_scan (ds tail : Word) :
    numeralScanner.Runs (scanFrame 4 (ds++tail) (List.replicate ds.length true) [])
      (ds.length+3) [true] := by
  induction ds with
  | nil => exact action_step (q' := 8) rfl rfl rfl rfl rfl (halt_scan tail [] true)
  | cons b ds ih =>
    simpa [Nat.add_comm,Nat.add_left_comm] using
      action_step (q := 4) (q' := 4) (i := b :: (ds++tail))
        (c := true :: List.replicate ds.length true) (o := [])
        rfl rfl rfl rfl rfl ih

private theorem count_scan (n : Nat) (xs count : Word) {t : Nat} {y : Word}
    (h : numeralScanner.Runs (scanFrame 1 xs (List.replicate n true ++ count) []) t y) :
    numeralScanner.Runs (scanFrame 1 (List.replicate n true ++ xs) count []) (t+n) y := by
  induction n generalizing count with
  | zero => exact h
  | succ n ih =>
    have h' : numeralScanner.Runs (scanFrame 1 xs (List.replicate n true ++ true :: count) []) t y := by
      simpa only [List.replicate_succ',List.append_assoc,List.singleton_append] using h
    exact action_step (q' := 1) rfl rfl rfl rfl rfl (ih (true::count) h')

private theorem scan_initial (w : Word) : numeralScanner.initial w = scanFrame 0 w [] [] := by
  unfold Machine.initial scanFrame
  congr 1
  funext j
  fin_cases j <;> rfl

/-- An actual bit run on any complete numeral frame, including a leading
zero or an empty payload. No polynomial bound depends on the value. -/
theorem numeralScanner_runs (ds tail : Word) :
    ∃ t ≤ 2*ds.length+5,
      (Program.primitive numeralScanner).Runs
        (List.replicate ds.length true ++ false :: (ds ++ tail)) t [canonicalDigits ds] := by
  cases ds with
  | nil =>
    refine ⟨3,by simp,?_⟩
    apply Program.Runs.primitive
    rw [scan_initial]
    exact (action_step (q := 0) (q' := 9) (i := false::tail) (c := []) (o := []) rfl rfl rfl rfl rfl (halt_scan (false::tail) [] false))
  | cons b bs =>
    have h : ∃ t ≤ bs.length+4,
        numeralScanner.Runs (scanFrame 2 (b :: (bs++tail)) (List.replicate (bs.length+1) true) [])
          t [canonicalDigits (b::bs)] := by
      cases b with
      | true =>
        refine ⟨bs.length+4,le_rfl,?_⟩
        have hb : canonicalDigits (true::bs) = true := by cases bs <;> rfl
        rw [hb]
        exact action_step (q' := 4) rfl rfl rfl rfl rfl (digits_scan bs tail)
      | false =>
        cases bs with
        | nil =>
          refine ⟨4,by simp,?_⟩
          exact action_step (q' := 3) rfl rfl rfl rfl rfl
            (action_step (q' := 8) rfl rfl rfl rfl rfl (halt_scan tail [] true))
        | cons x xs =>
          refine ⟨4,by simp,?_⟩
          exact action_step (q' := 3) rfl rfl rfl rfl rfl
            (action_step (q' := 9) rfl rfl rfl rfl rfl
              (halt_scan (x::(xs++tail)) (List.replicate ((x::xs).length) true) false))
    obtain ⟨t,ht,hr⟩ := h
    have hf : numeralScanner.Runs
        (scanFrame 1 (false :: ((b::bs) ++ tail)) (List.replicate bs.length true ++ [true]) []) (t+1)
        [canonicalDigits (b::bs)] := by
      have hc : List.replicate bs.length true ++ [true] = List.replicate (bs.length+1) true := by
        simp [List.replicate_succ']
      rw [hc]
      exact action_step (q' := 2) rfl rfl rfl rfl rfl hr
    have hc := count_scan bs.length (false :: ((b::bs) ++ tail)) [true] hf
    refine ⟨t+1+bs.length+1,by simp only [List.length_cons]; omega,.primitive ?_⟩
    rw [scan_initial]
    exact action_step (q := 0) (q' := 1) (i := true :: (List.replicate bs.length true ++ false :: ((b::bs) ++ tail))) (c := []) (o := []) rfl rfl rfl rfl rfl hc

#print axioms checkedNumeral_frame
#print axioms numeralScanner_runs

end WidthPaper.ReductionComplete



