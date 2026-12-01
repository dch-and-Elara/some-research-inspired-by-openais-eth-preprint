import StackBlocks
import ReductionNumeralSpec

set_option autoImplicit false

namespace WidthPaper.ReductionComplete.FrameLoad

open FinalHard.Blocks

/-- Bank 0 is the unread input, bank 2 the reversed payload, bank 3 the
physical digit count, and bank 4 the verdict. All other banks are retained. -/
abbrev load : Block 5 where
  states := 6
  entry := 0
  action q v :=
    let step (q' : Fin 6) (i d c o : StackOp) :=
      some (q', fun (j : Bank 5) =>
        if j.val = 0 then i else if j.val = 2 then d else if j.val = 3 then c
        else if j.val = 4 then o else .keep)
    let finish (b : Bool) := step 5 .keep .keep .keep (.push b)
    match q.val with
    | 0 => if v 0 = some true then step 1 .pop .keep (.push true) .keep else finish false
    | 1 =>
      match v 0 with
      | some true => step 1 .pop .keep (.push true) .keep
      | some false => step 2 .pop .keep .keep .keep
      | none => finish false
    | 2 =>
      match v 0 with
      | some b => step (if b then 4 else 3) .pop (.push b) .pop .keep
      | none => finish false
    | 3 => finish (v 3).isNone
    | 4 =>
      match v 3, v 0 with
      | none, _ => finish true
      | some _, some b => step 4 .pop (.push b) .pop .keep
      | _, _ => finish false
    | _ => none

def registers (base : Store 5) (i d c o : Word) : Store 5 := fun j =>
  if j.val = 0 then i else if j.val = 2 then d else if j.val = 3 then c
  else if j.val = 4 then o else base j

private def ops (i d c o : StackOp) (j : Bank 5) : StackOp :=
  if j.val = 0 then i else if j.val = 2 then d else if j.val = 3 then c
  else if j.val = 4 then o else .keep

private theorem next {base : Store 5} {q q' : Fin 6} {i d c o : Word}
    {a b e f : StackOp} {t : Nat} {out : Store 5}
    (ha : load.action q (tops (registers base i d c o)) = some (q',ops a b e f))
    (hr : load.Exec q' (registers base (a.apply i) (b.apply d) (e.apply c) (f.apply o)) t out) :
    load.Exec q (registers base i d c o) (t+1) out := by
  apply Block.Exec.step ha
  have eq : update (ops a b e f) (registers base i d c o) =
      registers base (a.apply i) (b.apply d) (e.apply c) (f.apply o) := by
    funext j
    fin_cases j <;> rfl
  rwa [eq]

private theorem finish {base : Store 5} {q : Fin 6} {i d c : Word} {b : Bool}
    (ha : load.action q (tops (registers base i d c [])) =
      some (5,ops .keep .keep .keep (.push b))) :
    load.Exec q (registers base i d c []) 2 (registers base i d c [b]) :=
  next ha (.done rfl)

/-- Once the first digit was nonzero, read precisely the pending digit
count. No scan is charged by the numeral value. -/
private theorem digits (base : Store 5) (ds rest d : Word) :
    load.Exec 4 (registers base (ds ++ rest) d (List.replicate ds.length true) [])
      (ds.length+2) (registers base rest (ds.reverse++d) [] [true]) := by
  induction ds generalizing d with
  | nil =>
    have h : load.action 4 (tops (registers base rest d [] [])) =
        some (5,ops .keep .keep .keep (.push true)) := by cases rest <;> rfl
    exact finish h
  | cons b bs ih =>
    have h := next (q := 4) (q' := 4) (i := b::(bs++rest)) (d := d)
      (c := true::List.replicate bs.length true) (o := [])
      (a := .pop) (b := .push b) (e := .pop) (f := .keep) rfl (ih (b::d))
    simpa only [List.reverse_cons,List.append_assoc,List.singleton_append,
      List.length_cons,List.replicate_succ,Nat.add_right_comm] using h

private theorem countPrefix (base : Store 5) (n : Nat) (xs count : Word) {t : Nat} {out : Store 5}
    (h : load.Exec 1 (registers base xs [] (List.replicate n true ++ count) []) t out) :
    load.Exec 1 (registers base (List.replicate n true ++ xs) [] count []) (t+n) out := by
  induction n generalizing count with
  | zero => exact h
  | succ n ih =>
    have h' : load.Exec 1 (registers base xs [] (List.replicate n true ++ true::count) []) t out := by
      simpa only [List.replicate_succ',List.append_assoc,List.singleton_append] using h
    exact next (q' := 1) (a := .pop) (b := .keep) (e := .push true) (f := .keep)
      rfl (ih (true::count) h')

/-- An embeddable stack block that physically leaves the unread suffix and
the next binary numeral on separate banks. It preserves all untargeted
banks so the caller can keep previously loaded values. -/
theorem load_frame (base : Store 5) (ds tail : Word) (ok : canonicalDigits ds = true) :
    load.Run (registers base (List.replicate ds.length true ++ false::(ds++tail)) [] [] [])
      (2*ds.length+3) (registers base tail ds.reverse [] [true]) := by
  cases ds with
  | nil => simp [canonicalDigits] at ok
  | cons b bs =>
    have atFirst : load.Exec 2 (registers base ((b::bs) ++ tail) []
        (List.replicate (bs.length+1) true) []) (bs.length+3)
        (registers base tail (b::bs).reverse [] [true]) := by
      cases b
      · cases bs with
        | nil =>
          exact next (q' := 3) (a := .pop) (b := .push false) (e := .pop) (f := .keep)
            rfl (finish (q := 3) rfl)
        | cons v vs => simp [canonicalDigits] at ok
      · have h := next (q := 2) (q' := 4) (i := true::(bs++tail)) (d := [])
          (c := true::List.replicate bs.length true) (o := [])
          (a := .pop) (b := .push true) (e := .pop) (f := .keep) rfl (digits base bs tail [true])
        simpa only [List.cons_append,List.replicate_succ,List.reverse_cons] using h
    have atGate : load.Exec 1 (registers base (false :: ((b::bs) ++ tail)) []
        (List.replicate bs.length true ++ [true]) []) (bs.length+3+1)
        (registers base tail (b::bs).reverse [] [true]) := by
      rw [← List.replicate_succ']
      exact next (q' := 2) (a := .pop) (b := .keep) (e := .keep) (f := .keep) rfl atFirst
    have h := next (q := 0) (q' := 1)
      (i := true :: (List.replicate bs.length true ++ false :: ((b::bs) ++ tail)))
      (d := []) (c := []) (o := [])
      (a := .pop) (b := .keep) (e := .push true) (f := .keep) rfl
      (countPrefix base bs.length (false :: ((b::bs) ++ tail)) [true] atGate)
    have ht : bs.length+3+1+bs.length+1 = 2*(b::bs).length+3 := by simp; omega
    simpa only [ht,List.length_cons,List.replicate_succ,List.cons_append] using h

theorem checked_frame (ds tail : Word) :
    checkedNumeral (List.replicate ds.length true ++ false :: (ds ++ tail)) =
      if canonicalDigits ds then some (ds,tail) else none := by
  simpa only [List.append_assoc,List.cons_append] using checkedNumeral_frame ds tail

theorem load_checked (base : Store 5) {w ds tail : Word}
    (h : checkedNumeral w = some (ds,tail)) :
    ∃ t ≤ 2*w.length+4,
      load.Run (registers base w [] [] []) t (registers base tail ds.reverse [] [true]) := by
  obtain ⟨_,rfl⟩ := checkedNumeral_value h
  rw [checked_frame] at h
  by_cases hd : canonicalDigits ds = true
  · refine ⟨2*ds.length+3, ?_, load_frame base ds tail hd⟩
    simp
    omega
  · simp [hd] at h


private theorem short (base : Store 5) (d xs : Word) (missing : Nat) :
    ∃ final, load.Exec 4
      (registers base xs d (List.replicate (xs.length+missing+1) true) [])
      (xs.length+2) final ∧ final 4 = [false] := by
  induction xs generalizing d with
  | nil =>
    simp only [List.length_nil,Nat.zero_add]
    refine ⟨registers base [] d (List.replicate (missing+1) true) [false], ?_, rfl⟩
    exact finish (q := 4) rfl
  | cons b bs ih =>
    obtain ⟨j,hj,hf⟩ := ih (b::d)
    have hr := next (q := 4) (q' := 4) (i := b::bs) (d := d)
      (c := true :: List.replicate (bs.length+missing+1) true) (o := [])
      (a := .pop) (b := .push b) (e := .pop) (f := .keep) rfl hj
    have eq : (b::bs).length+missing+1 = (bs.length+missing+1)+1 := by simp; omega
    refine ⟨j, ?_, hf⟩
    rw [eq,List.replicate_succ]
    simpa only [List.length_cons,Nat.add_right_comm] using hr

private theorem reject_after_prefix (base : Store 5) (n : Nat) (tail : Word) :
    checkedNumeral (List.replicate (n+1) true ++ false::tail) = none →
    ∃ t ≤ 2*(List.replicate (n+1) true ++ false::tail).length+3,
      ∃ final, load.Run (registers base (List.replicate (n+1) true ++ false::tail) [] [] []) t final ∧
        final 4 = [false] := by
  intro bad
  have onDigits : ∃ t ≤ tail.length+2,
      ∃ final, load.Exec 2 (registers base tail [] (List.replicate (n+1) true) []) t final ∧
        final 4 = [false] := by
    cases tail with
    | nil =>
      exact ⟨2,le_rfl,_,finish (q := 2) rfl,rfl⟩
    | cons b rest =>
      cases b
      · cases n with
        | zero =>
          rw [show List.replicate (0+1) true ++ false :: false :: rest =
            List.replicate ([false] : Word).length true ++ false :: (([false] : Word) ++ rest) by rfl,
            checked_frame] at bad
          simp [canonicalDigits] at bad
        | succ n =>
          have hr := next (base := base) (q := 2) (q' := 3) (i := false::rest) (d := [])
            (c := true::true::List.replicate n true) (o := [])
            (a := .pop) (b := .push false) (e := .pop) (f := .keep) rfl (finish (q := 3) (b := false) rfl)
          exact ⟨3,by simp,_,hr,rfl⟩
      · by_cases long : n ≤ rest.length
        · have eq : true::rest = (true::rest.take n) ++ rest.drop n := by simp
          have len : (true::rest.take n).length = n+1 := by simp [List.length_take,Nat.min_eq_left long]
          rw [eq,← len,checked_frame] at bad
          have ok : canonicalDigits (true::rest.take n) = true := by cases rest.take n <;> rfl
          simp [ok] at bad
        · let missing := n-(rest.length+1)
          have eq : rest.length+missing+1 = n := by dsimp [missing]; omega
          obtain ⟨final,h,hf⟩ := short base [true] rest missing
          rw [eq] at h
          have hr := next (q := 2) (q' := 4) (i := true::rest) (d := [])
            (c := true::List.replicate n true) (o := [])
            (a := .pop) (b := .push true) (e := .pop) (f := .keep) rfl h
          exact ⟨rest.length+2+1,by simp,final,hr,hf⟩
  obtain ⟨t,ht,final,hr,hf⟩ := onDigits
  have gate : load.Exec 1 (registers base (false::tail) []
      (List.replicate n true ++ [true]) []) (t+1) final := by
    rw [← List.replicate_succ']
    exact next (q' := 2) (a := .pop) (b := .keep) (e := .keep) (f := .keep) rfl hr
  have run := next (q := 0) (q' := 1)
    (i := true::(List.replicate n true ++ false::tail)) (d := []) (c := []) (o := [])
    (a := .pop) (b := .keep) (e := .push true) (f := .keep) rfl
    (countPrefix base n (false::tail) [true] gate)
  exact ⟨t+1+n+1,by simp; omega,final,run,hf⟩

private theorem split_prefix (w : Word) :
    (∃ n, w = List.replicate n true) ∨
      ∃ n tail, w = List.replicate n true ++ false::tail := by
  induction w with
  | nil => exact Or.inl ⟨0,rfl⟩
  | cons b bs ih =>
    cases b
    · exact Or.inr ⟨0,bs,rfl⟩
    · rcases ih with ⟨n,rfl⟩ | ⟨n,tail,rfl⟩
      · exact Or.inl ⟨n+1,rfl⟩
      · exact Or.inr ⟨n+1,tail,rfl⟩

theorem load_rejects (base : Store 5) (w : Word) (bad : checkedNumeral w = none) :
    ∃ t ≤ 2*w.length+3, ∃ final, load.Run (registers base w [] [] []) t final ∧
      final 4 = [false] := by
  rcases split_prefix w with ⟨n,rfl⟩ | ⟨n,tail,rfl⟩
  · cases n with
    | zero => exact ⟨2,by decide,_,finish (q := 0) rfl,rfl⟩
    | succ n =>
      have stop : load.Exec 1 (registers base [] [] (List.replicate n true ++ [true]) []) 2
          (registers base [] [] (List.replicate n true ++ [true]) [false]) := finish rfl
      have run := next (q := 0) (q' := 1)
        (i := true::List.replicate n true) (d := []) (c := []) (o := [])
        (a := .pop) (b := .keep) (e := .push true) (f := .keep) rfl
        (by simpa only [List.append_nil] using countPrefix base n [] [true] stop)
      exact ⟨2+n+1,by simp; omega,_,run,rfl⟩
  · cases n with
    | zero => exact ⟨2,by simp,_,finish (q := 0) rfl,rfl⟩
    | succ n => exact reject_after_prefix base n tail bad

#print axioms load_rejects


#print axioms load_frame
#print axioms load_checked

end WidthPaper.ReductionComplete.FrameLoad

