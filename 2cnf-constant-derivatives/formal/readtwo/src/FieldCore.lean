import RawInvariantSound
import ReadTwoStackLookup

namespace WidthPaper.ReadTwo.Complete.Field

open StackCanonical
open StackLookup (regs ops)

set_option autoImplicit false
set_option maxHeartbeats 4200000

/-- The parser leaves unconsumed input in place and returns two complete copies of the digits in input order. A caller can retain the
budget stream while using the other copy for binary counters. -/
def machine : Machine where
  work := 3
  states := 8
  start := 0
  action q top :=
    let go (s : Fin 8) (a b c d e : StackOp) := some (s,ops a b c d e)
    let reject := go 7 .keep .keep .keep .keep .keep
    match q.val,top 0 with
    | 0,some true => go 1 .pop .keep (.push true) .keep .keep
    | 1,some true => go 1 .pop .keep (.push true) .keep .keep
    | 1,some false => go 2 .pop .keep .keep .keep .keep
    | 2,some true => go 4 .pop .keep .pop (.push true) .keep
    | 2,some false => go 3 .pop .keep .pop (.push false) .keep
    | 3,_ => if (top 2).isNone then go 5 .keep .keep .keep .keep .keep else reject
    | 4,_ =>
      if (top 2).isNone then go 5 .keep .keep .keep .keep .keep
      else match top 0 with
        | some b => go 4 .pop .keep .pop (.push b) .keep
        | none => reject
    | 5,_ =>
      match top 3 with
      | some b => go 5 .keep (.push b) .keep .pop (.push b)
      | none => go 6 .keep .keep .keep .keep .keep
    | 6,_ | 7,_ => none
    | _,_ => reject

def frame (q : Fin 8) (i o ticks reversed copied : Word) : Frame machine :=
  ⟨q,regs i o ticks reversed copied⟩

private theorem step {q q' : Fin 8} {i o l r c : Word} {I O L R C : StackOp}
    (h : machine.action q (fun j => (regs i o l r c j).head?) = some (q',ops I O L R C)) :
    StackSteps machine (frame q i o l r c) 1
      (frame q' (I.apply i) (O.apply o) (L.apply l) (R.apply r) (C.apply c)) := by
  apply StackSteps.cons h
  have eq : (fun j => (ops I O L R C j).apply (regs i o l r c j)) =
      regs (I.apply i) (O.apply o) (L.apply l) (R.apply r) (C.apply c) := by
    funext j
    fin_cases j <;> rfl
  exact (congrArg (fun t : Fin 5 → Word => (⟨q',t⟩ : Frame machine)) eq).symm ▸ .nil _

private theorem finish (i o r c : Word) :
    StackSteps machine (frame 5 i o [] r c) (r.length+1)
      (frame 6 i (r.reverse++o) [] [] (r.reverse++c)) := by
  induction r generalizing o c with
  | nil => exact step (I := .keep) (O := .keep) (L := .keep) (R := .keep) (C := .keep) rfl
  | cons b bs ih =>
    have h := step (q := 5) (q' := 5) (i := i) (o := o) (l := []) (r := b::bs) (c := c)
      (I := .keep) (O := .push b) (L := .keep) (R := .pop) (C := .push b) rfl
    simpa [List.reverse_cons,List.append_assoc,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using
      h.trans (ih (b::o) (b::c))

private theorem takePayload (n : Nat) (i rev : Word) :
    ∃ t ≤ min n i.length+rev.length+n+3, ∃ g,
      StackSteps machine (frame 4 i [] (List.replicate n true) rev []) t g ∧
        (if n ≤ i.length then
          g = frame 6 (i.drop n) (rev.reverse++i.take n) [] [] (rev.reverse++i.take n)
         else g.state = (7 : Fin 8)) := by
  induction n generalizing i rev with
  | zero =>
    have h : StackSteps machine (frame 4 i [] [] rev []) 1 (frame 5 i [] [] rev []) := by
      cases i <;> exact step (I := .keep) (O := .keep) (L := .keep) (R := .keep) (C := .keep) rfl
    exact ⟨1+(rev.length+1),by simp; omega,_,h.trans (finish i [] rev []),by simp⟩
  | succ n ih =>
    cases i with
    | nil =>
      have h := step (q := 4) (q' := 7) (i := []) (o := []) (l := true::List.replicate n true) (r := rev) (c := [])
        (I := .keep) (O := .keep) (L := .keep) (R := .keep) (C := .keep) rfl
      exact ⟨1,by simp,_,h,rfl⟩
    | cons b bs =>
      have h := step (q := 4) (q' := 4) (i := b::bs) (o := []) (l := true::List.replicate n true) (r := rev) (c := [])
        (I := .pop) (O := .keep) (L := .pop) (R := .push b) (C := .keep) rfl
      obtain ⟨t,ht,g,hr,hg⟩ := ih bs (b::rev)
      refine ⟨1+t,?_,g,h.trans hr,?_⟩
      · simp only [List.length_cons] at ht ⊢
        have hmin : min (n+1) (bs.length+1) = min n bs.length+1 := by omega
        rw [hmin]
        omega
      · simpa only [List.length_cons,Nat.add_le_add_iff_right,List.drop_succ_cons,List.take_succ_cons,
          List.reverse_cons,List.append_assoc,List.singleton_append] using hg

/-- A rejected parse is represented only by the failed control label.
A successful parse identifies every output stack needed by the caller. -/
def result (parsed : Option (Word × Word)) (g : Frame machine) : Prop :=
  match parsed with
  | none => g.state = (7 : Fin 8)
  | some (ds,tail) => g = frame 6 tail ds [] [] ds

private theorem firstDigit (n : Nat) (w : Word) :
    ∃ t ≤ 2*(n+1)+4, ∃ g,
      StackSteps machine (frame 2 w [] (List.replicate (n+1) true) [] []) t g ∧
      result (if n+1 ≤ w.length ∧ canonical (w.take (n+1)) = true then
        some (w.take (n+1),w.drop (n+1)) else none) g := by
  cases w with
  | nil =>
    have h := step (q := 2) (q' := 7) (i := []) (o := []) (l := List.replicate (n+1) true) (r := []) (c := [])
      (I := .keep) (O := .keep) (L := .keep) (R := .keep) (C := .keep) rfl
    exact ⟨1,by omega,_,h,by simp [result,frame]⟩
  | cons b w =>
    cases b
    · have h := step (q := 2) (q' := 3) (i := false::w) (o := []) (l := true::List.replicate n true) (r := []) (c := [])
        (I := .pop) (O := .keep) (L := .pop) (R := .push false) (C := .keep) rfl
      cases n with
      | zero =>
        have h' := step (q := 3) (q' := 5) (i := w) (o := []) (l := []) (r := [false]) (c := [])
          (I := .keep) (O := .keep) (L := .keep) (R := .keep) (C := .keep) rfl
        exact ⟨4,by decide,_,h.trans (h'.trans (finish w [] [false] [])),by simp [result,canonical]⟩
      | succ n =>
        have h' := step (q := 3) (q' := 7) (i := w) (o := []) (l := true::List.replicate n true) (r := [false]) (c := [])
          (I := .keep) (O := .keep) (L := .keep) (R := .keep) (C := .keep) rfl
        refine ⟨2,by omega,_,h.trans h',?_⟩
        by_cases hlen : n+1 ≤ w.length
        · have hnonempty : w.take (n+1) ≠ [] := by
            intro he
            have hh := congrArg List.length he
            simp [Nat.min_eq_left hlen] at hh
          cases e : w.take (n+1) with
          | nil => exact (hnonempty e).elim
          | cons x xs => simp [List.take_succ_cons,e,canonical,result,frame]
        · simp [hlen,result,frame]
    · have h := step (q := 2) (q' := 4) (i := true::w) (o := []) (l := true::List.replicate n true) (r := []) (c := [])
        (I := .pop) (O := .keep) (L := .pop) (R := .push true) (C := .keep) rfl
      obtain ⟨t,ht,g,hr,hg⟩ := takePayload n w [true]
      refine ⟨1+t,by simp at ht; omega,g,h.trans hr,?_⟩
      by_cases hf : n ≤ w.length <;> cases he : w.take n <;>
        simpa [result,canonical,List.take_succ_cons,List.drop_succ_cons,he,hf] using hg

private theorem readRest (w : Word) (n : Nat) :
    ∃ t ≤ 3*w.length+2*(n+1)+5, ∃ g,
      StackSteps machine (frame 1 w [] (List.replicate (n+1) true) [] []) t g ∧
      result (do
        let (k,s) ← readPrefixLength w
        let width := k+(n+1)
        if width ≤ s.length ∧ canonical (s.take width) = true then
          some (s.take width,s.drop width) else none) g := by
  induction w generalizing n with
  | nil =>
    have h := step (q := 1) (q' := 7) (i := []) (o := []) (l := List.replicate (n+1) true) (r := []) (c := [])
      (I := .keep) (O := .keep) (L := .keep) (R := .keep) (C := .keep) rfl
    exact ⟨1,by simp,_,h,rfl⟩
  | cons b w ih =>
    cases b
    · have h := step (q := 1) (q' := 2) (i := false::w) (o := []) (l := List.replicate (n+1) true) (r := []) (c := [])
        (I := .pop) (O := .keep) (L := .keep) (R := .keep) (C := .keep) rfl
      obtain ⟨t,ht,g,hr,hg⟩ := firstDigit n w
      exact ⟨1+t,by simp; omega,g,h.trans hr,by simpa [readPrefixLength] using hg⟩
    · have h := step (q := 1) (q' := 1) (i := true::w) (o := []) (l := List.replicate (n+1) true) (r := []) (c := [])
        (I := .pop) (O := .keep) (L := .push true) (R := .keep) (C := .keep) rfl
      obtain ⟨t,ht,g,hr,hg⟩ := ih (n+1)
      have same : List.replicate (n+1+1) true = true::List.replicate (n+1) true := List.replicate_succ
      rw [same] at hr
      refine ⟨1+t,by simp; omega,g,h.trans hr,?_⟩
      cases e : readPrefixLength w with
      | none => simpa [readPrefixLength,e] using hg
      | some p =>
        obtain ⟨k,s⟩ := p
        simpa [readPrefixLength,e,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using hg

theorem decode_steps (w : Word) :
    ∃ t ≤ 3*w.length+8, ∃ g,
      StackSteps machine (frame 0 w [] [] [] []) t g ∧ result (readCanonical w) g := by
  cases w with
  | nil =>
    have h := step (q := 0) (q' := 7) (i := []) (o := []) (l := []) (r := []) (c := [])
      (I := .keep) (O := .keep) (L := .keep) (R := .keep) (C := .keep) rfl
    exact ⟨1,by decide,_,h,rfl⟩
  | cons b w =>
    cases b
    · have h := step (q := 0) (q' := 7) (i := false::w) (o := []) (l := []) (r := []) (c := [])
        (I := .keep) (O := .keep) (L := .keep) (R := .keep) (C := .keep) rfl
      exact ⟨1,by simp,_,h,by simp [readCanonical,StackNat.readField,readPrefixLength,canonical,result,frame]⟩
    · have h := step (q := 0) (q' := 1) (i := true::w) (o := []) (l := []) (r := []) (c := [])
        (I := .pop) (O := .keep) (L := .push true) (R := .keep) (C := .keep) rfl
      obtain ⟨t,ht,g,hr,hg⟩ := readRest w 0
      refine ⟨1+t,by simp at ht ⊢; omega,g,h.trans hr,?_⟩
      cases e : readPrefixLength w with
      | none => simpa [readCanonical,StackNat.readField,readPrefixLength,e] using hg
      | some p =>
        obtain ⟨n,t⟩ := p
        by_cases hf : n+1 ≤ t.length <;> by_cases hc : canonical (t.take (n+1)) = true <;>
          simpa [readCanonical,StackNat.readField,readPrefixLength,e,hf,hc] using hg

#print axioms decode_steps
end WidthPaper.ReadTwo.Complete.Field
