import WitnessMachine

namespace WidthPaper.FinalHard

set_option autoImplicit false

private def slots {α : Type} (a b c d e : α) : Fin 5 → α
  | ⟨0,_⟩ => a
  | ⟨1,_⟩ => b
  | ⟨2,_⟩ => c
  | ⟨3,_⟩ => d
  | ⟨_,_⟩ => e

private abbrev hold := slots StackOp.keep .keep .keep .keep .keep
private abbrev reject := slots StackOp.keep (.push false) .keep .keep .keep

/-- Read the unary x length, save its prefix, and strip the last-one
witness delimiter. The flag separates rejection from a valid empty witness. -/
def unpackPair : Machine where
  work := 3
  states := 7
  start := 0
  action p top :=
    match p.val with
    | 0 =>
      match top 0 with
      | some true => some (0,slots .pop .keep (.push true) (.push true) .keep)
      | some false => some (1,slots .pop .keep .keep (.push false) .keep)
      | none => some (6,reject)
    | 1 =>
      if (top 2).isNone then some (2,hold)
      else match top 0 with
        | some b => some (1,slots .pop .keep .pop (.push b) .keep)
        | none => some (6,reject)
    | 2 =>
      match top 0 with
      | some b => some (2,slots .pop .keep .keep .keep (.push b))
      | none => some (3,hold)
    | 3 =>
      match top 4 with
      | some false => some (3,slots .keep .keep .keep .keep .pop)
      | some true => some (4,slots .keep .keep .keep .keep .pop)
      | none => some (6,reject)
    | 4 =>
      match top 4 with
      | some b => some (4,slots .keep (.push b) .keep .keep .pop)
      | none => some (5,hold)
    | 5 =>
      match top 3 with
      | some b => some (5,slots .keep (.push b) .keep .pop .keep)
      | none => some (6,slots .keep (.push true) .keep .keep .keep)
    | _ => none

private def frame (q : Fin 7) (i o n pr w : Word) : Frame unpackPair :=
  ⟨q,slots i o n pr w⟩

private theorem step {p q : Fin 7} {i o n pr w out : Word} {t : Nat}
    {a b c d e : StackOp}
    (h : unpackPair.action p (fun j => ((frame p i o n pr w).stack j).head?) =
      some (q,slots a b c d e))
    (next : unpackPair.Runs (frame q (a.apply i) (b.apply o)
      (c.apply n) (d.apply pr) (e.apply w)) t out) :
    unpackPair.Runs (frame p i o n pr w) (t+1) out := by
  refine Machine.Runs.next h ?_
  convert next using 1
  congr 1
  funext j
  fin_cases j <;> rfl

private theorem finish (i o n pr w : Word) : unpackPair.Runs (frame 6 i o n pr w) 1 o :=
  Machine.Runs.halt rfl

private theorem prepend (pr out : Word) :
    unpackPair.Runs (frame 5 [] out [] pr []) (pr.length+2) (true :: pr.reverse ++ out) := by
  induction pr generalizing out with
  | nil =>
    exact step (p := 5) (q := 6) (a := .keep) (b := .push true)
      (c := .keep) (d := .keep) (e := .keep) rfl (finish [] (true :: out) [] [] [])
  | cons b pr ih =>
    have h := step (p := 5) (q := 5) (a := .keep) (b := .push b)
      (c := .keep) (d := .pop) (e := .keep) (i := []) (o := out) (n := [])
      (pr := b :: pr) (w := []) rfl (ih (b :: out))
    simpa [List.reverse_cons,List.append_assoc,Nat.add_right_comm] using h

private theorem restore (pr w acc : Word) :
    unpackPair.Runs (frame 4 [] acc [] pr w)
      (w.length+pr.length+3) (true :: pr.reverse ++ w.reverse ++ acc) := by
  induction w generalizing acc with
  | nil =>
    have h := step (p := 4) (q := 5) (a := .keep) (b := .keep) (c := .keep)
      (d := .keep) (e := .keep) rfl (prepend pr acc)
    simpa [List.append_assoc] using h
  | cons b w ih =>
    have h := step (p := 4) (q := 4) (a := .keep) (b := .push b) (c := .keep)
      (d := .keep) (e := .pop) (i := []) (o := acc) (n := []) (pr := pr)
      (w := b :: w) rfl (ih (b :: acc))
    simpa [List.reverse_cons,List.append_assoc,Nat.add_right_comm] using h

private def unpacked (pr padded : Word) : Word :=
  match unpadWitness padded with
  | none => [false]
  | some w => true :: pr ++ w

private def fromRev (pr rev : Word) : Word :=
  match rev.dropWhile (! ·) with
  | [] => [false]
  | _ :: w => true :: pr.reverse ++ w.reverse

private theorem trim (pr rev : Word) :
    ∃ t ≤ rev.length+pr.length+3,
      unpackPair.Runs (frame 3 [] [] [] pr rev) t (fromRev pr rev) := by
  induction rev with
  | nil =>
    refine ⟨2,by simp,?_⟩
    exact step (p := 3) (q := 6) (a := .keep) (b := .push false)
      (c := .keep) (d := .keep) (e := .keep) rfl (finish [] [false] [] pr [])
  | cons b tl ih =>
    cases b
    · obtain ⟨t,ht,run⟩ := ih
      refine ⟨t+1,by simp; omega,?_⟩
      exact step (p := 3) (q := 3) (a := .keep) (b := .keep) (c := .keep)
        (d := .keep) (e := .pop) (i := []) (o := []) (n := []) (pr := pr)
        (w := false :: tl) rfl run
    · refine ⟨tl.length+pr.length+3+1,by simp; omega,?_⟩
      apply step (p := 3) (q := 4) (a := .keep) (b := .keep) (c := .keep)
        (d := .keep) (e := .pop) (i := []) (o := []) (n := []) (pr := pr)
        (w := true :: tl) rfl
      simpa [fromRev] using restore pr tl []

private theorem reverseTail (w pr acc : Word) {t : Nat} {out : Word}
    (next : unpackPair.Runs (frame 3 [] [] [] pr (w.reverse ++ acc)) t out) :
    unpackPair.Runs (frame 2 w [] [] pr acc) (t+1+w.length) out := by
  induction w generalizing acc with
  | nil =>
    exact step (p := 2) (q := 3) (a := .keep) (b := .keep)
      (c := .keep) (d := .keep) (e := .keep) rfl (by simpa using next)
  | cons b w ih =>
    have h := step (p := 2) (q := 2) (a := .pop) (b := .keep) (c := .keep)
      (d := .keep) (e := .push b) (i := b :: w) (o := []) (n := []) (pr := pr)
      (w := acc) rfl (ih (b :: acc) (by simpa [List.reverse_cons,List.append_assoc] using next))
    simpa [Nat.add_assoc] using h

private theorem readData (x w pr : Word) {t : Nat} {out : Word}
    (next : unpackPair.Runs (frame 2 w [] [] (x.reverse ++ pr) []) t out) :
    unpackPair.Runs (frame 1 (x++w) [] (List.replicate x.length true) pr [])
      (t+1+x.length) out := by
  induction x generalizing pr with
  | nil =>
    exact step (p := 1) (q := 2) (a := .keep) (b := .keep)
      (c := .keep) (d := .keep) (e := .keep) rfl (by simpa using next)
  | cons b x ih =>
    have h := step (p := 1) (q := 1) (a := .pop) (b := .keep) (c := .pop)
      (d := .push b) (e := .keep) (i := b :: (x++w)) (o := [])
      (n := List.replicate (x.length+1) true) (pr := pr) (w := []) rfl
      (ih (b :: pr) (by simpa [List.reverse_cons,List.append_assoc] using next))
    simpa [Nat.add_assoc] using h

private theorem readHeader (m n : Nat) (tail : Word) {t : Nat} {out : Word}
    (next : unpackPair.Runs
      (frame 1 tail [] (List.replicate (m+n) true) (false :: List.replicate (m+n) true) []) t out) :
    unpackPair.Runs (frame 0 (List.replicate m true ++ false :: tail) []
      (List.replicate n true) (List.replicate n true) []) (t+1+m) out := by
  induction m generalizing n with
  | zero =>
    exact step (p := 0) (q := 1) (a := .pop) (b := .keep)
      (c := .keep) (d := .push false) (e := .keep) rfl (by simpa using next)
  | succ m ih =>
    have he : m+(n+1) = m+1+n := by omega
    have h := step (p := 0) (q := 0) (a := .pop) (b := .keep) (c := .push true)
      (d := .push true) (e := .keep) (i := List.replicate (m+1) true ++ false :: tail)
      (o := []) (n := List.replicate n true) (pr := List.replicate n true) (w := []) rfl
      (ih (n+1) (by simpa only [he] using next))
    exact h

theorem unpackPair_run (x payload : Word) :
    ∃ t ≤ 4*x.length+2*payload.length+7,
      (Program.primitive unpackPair).Runs (pairWord x payload) t
        (match unpadWitness payload with
        | none => [false]
        | some w => true :: pairWord x w) := by
  let pre := List.replicate x.length true ++ false :: x
  let pr := x.reverse ++ false :: List.replicate x.length true
  have hrev : pr.reverse = pre := by
    simp [pre,pr,List.reverse_cons,List.reverse_append,List.reverse_replicate,List.append_assoc]
  have ho : fromRev pr payload.reverse = unpacked pre payload := by
    unfold fromRev unpacked unpadWitness
    rw [hrev]
    cases payload.reverse.dropWhile (! ·) <;> rfl
  have he : unpacked pre payload =
      (match unpadWitness payload with | none => [false] | some w => true :: pairWord x w) := by
    unfold unpacked
    cases unpadWitness payload <;> simp [pre,pairWord,List.append_assoc]
  obtain ⟨t,ht,h⟩ := trim pr payload.reverse
  have ha := reverseTail payload pr [] (by simpa only [List.append_nil] using h)
  have hb := readData x payload (false :: List.replicate x.length true) ha
  have hc := readHeader x.length 0 (x++payload) (by simpa only [Nat.add_zero] using hb)
  have hw : unpackPair.initial (pairWord x payload) =
      frame 0 (List.replicate x.length true ++ false :: (x++payload)) [] [] [] [] := by
    unfold Machine.initial frame pairWord
    congr 1
    funext j
    fin_cases j <;> simp [slots,List.append_assoc]
  rw [ho,he] at hc
  refine ⟨t+1+payload.length+1+x.length+1+x.length,?_, .primitive (hw.symm ▸ hc)⟩
  simp [pr] at ht
  omega

private theorem shortData (x : Word) (extra : Nat) (pr : Word) :
    unpackPair.Runs (frame 1 x [] (List.replicate (x.length+extra+1) true) pr [])
      (x.length+2) [false] := by
  induction x generalizing pr with
  | nil =>
    simp only [List.length_nil,Nat.zero_add]
    exact step (p := 1) (q := 6) (a := .keep) (b := .push false)
      (c := .keep) (d := .keep) (e := .keep) (i := []) (o := [])
      (n := List.replicate (extra+1) true) (pr := pr) (w := []) rfl (finish _ _ _ _ _)
  | cons b x ih =>
    have h := step (p := 1) (q := 1) (a := .pop) (b := .keep) (c := .pop)
      (d := .push b) (e := .keep) (i := b :: x) (o := [])
      (n := List.replicate (x.length+extra+1+1) true) (pr := pr) (w := []) rfl (ih (b :: pr))
    simpa [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using h

private theorem noHeader (m n : Nat) :
    unpackPair.Runs (frame 0 (List.replicate m true) [] (List.replicate n true)
      (List.replicate n true) []) (m+2) [false] := by
  induction m generalizing n with
  | zero =>
    exact step (p := 0) (q := 6) (a := .keep) (b := .push false)
      (c := .keep) (d := .keep) (e := .keep) (i := []) (o := [])
      (n := List.replicate n true) (pr := List.replicate n true) (w := []) rfl (finish _ _ _ _ _)
  | succ m ih =>
    have h := step (p := 0) (q := 0) (a := .pop) (b := .keep) (c := .push true)
      (d := .push true) (e := .keep) (i := List.replicate (m+1) true) (o := [])
      (n := List.replicate n true) (pr := List.replicate n true) (w := []) rfl (ih (n+1))
    simpa [Nat.add_right_comm] using h

private theorem findHeader (raw : Word) :
    (∃ m, raw = List.replicate m true) ∨
      (∃ m tail, raw = List.replicate m true ++ false :: tail) := by
  induction raw with
  | nil => exact Or.inl ⟨0,rfl⟩
  | cons b tail ih =>
    cases b
    · exact Or.inr ⟨0,tail,rfl⟩
    · rcases ih with ⟨m,hm⟩ | ⟨m,rest,hm⟩
      · exact Or.inl ⟨m+1,congrArg (true :: ·) hm⟩
      · exact Or.inr ⟨m+1,rest,congrArg (true :: ·) hm⟩

/-- Reject malformed headers and short raw inputs, including the empty word. -/
theorem unpackPair_reject (raw : Word) (bad : ¬ ∃ x w, raw = pairWord x w) :
    ∃ t ≤ 2*raw.length+5, (Program.primitive unpackPair).Runs raw t [false] := by
  have hi (raw : Word) : unpackPair.initial raw = frame 0 raw [] [] [] [] := by
    unfold Machine.initial frame
    congr 1
    funext j
    fin_cases j <;> rfl
  rcases findHeader raw with ⟨m,rfl⟩ | ⟨m,tail,rfl⟩
  · exact ⟨m+2,by simp; omega,.primitive ((hi _).symm ▸ noHeader m 0)⟩
  · have hshort : tail.length < m := by
      by_contra! h
      exact bad ⟨tail.take m,tail.drop m,by
        unfold pairWord
        rw [List.length_take,Nat.min_eq_left h]
        simp [List.append_assoc,List.take_append_drop]⟩
    let extra := m-tail.length-1
    have he : tail.length+extra+1 = m := by dsimp [extra]; omega
    have hx := shortData tail extra (false :: List.replicate m true)
    rw [he] at hx
    have hs := readHeader m 0 tail (by simpa only [Nat.add_zero] using hx)
    exact ⟨tail.length+2+1+m,by simp; omega,.primitive ((hi _).symm ▸ hs)⟩

end WidthPaper.FinalHard

#print axioms WidthPaper.FinalHard.unpackPair_run
#print axioms WidthPaper.FinalHard.unpackPair_reject
