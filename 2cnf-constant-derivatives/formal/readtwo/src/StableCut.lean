import HostSplit
import BodyMachine

namespace WidthPaper.ReadTwo.Complete.StableCut

open BodyMachine (signedField signedClause signedStream)
set_option autoImplicit false
set_option maxHeartbeats 3200000

/-- Input register holds the signed clauses, register 2 the unary
zero-based position. The first pass reverses the skipped prefix; a hit
copies the full signed clause into register 4 and restores the prefix
onto the suffix in register 0. -/
def machine : Machine where
  work := 4
  states := 14
  start := 0
  action q top :=
    let go (s : Fin 14) (i p tmp found sel : StackOp) := some (s,![i,.keep,p,tmp,found,sel])
    let mode := q.val ≥ 5
    let save (s : Fin 14) (b : Bool) := if mode then go s .pop .keep .keep (.push b) .keep
      else go s .pop .keep (.push b) .keep .keep
    match q.val with
    | 0 =>
      match top 2 with
      | none => go 13 .keep .keep .keep .keep .keep
      | some b => go (if b then 1 else 5) .keep .pop .keep .keep .keep
    | 1 | 5 =>
      match top 0 with
      | some true => save (if mode then 6 else 2) true
      | some false => save (if mode then 9 else 0) false
      | none => none
    | 2 | 6 =>
      match top 0 with
      | some b => save (if mode then 7 else 3) b
      | none => none
    | 3 | 7 =>
      match top 0 with
      | some true => save (if mode then 8 else 4) true
      | some false => save (if mode then 5 else 1) false
      | none => none
    | 4 | 8 =>
      match top 0 with
      | some b => save (if mode then 7 else 3) b
      | none => none
    | 9 =>
      match top 3 with
      | none => go 10 .keep .keep .keep .keep .keep
      | some b => go 9 (.push b) .keep .pop .keep .keep
    | 10 =>
      match top 4 with
      | none => go 12 .keep .keep .keep .keep .keep
      | some b => go 10 .keep .keep .keep .pop (.push b)
    | _ => none

def frame (q : Fin 14) (input pos tmp found selected : Word) : Frame machine :=
  ⟨q,![input,[],pos,tmp,found,selected]⟩

private theorem step {q q' : Fin 14} {i p r f c : Word} {I P R F C : StackOp}
    (h : machine.action q (fun j => ((frame q i p r f c).stack j).head?) =
      some (q',![I,.keep,P,R,F,C])) :
    StackSteps machine (frame q i p r f c) 1 (frame q' (I.apply i) (P.apply p)
      (R.apply r) (F.apply f) (C.apply c)) := by
  apply StackSteps.cons h
  have hs : (fun j => (![I,.keep,P,R,F,C] j).apply ((frame q i p r f c).stack j)) =
      (frame q' (I.apply i) (P.apply p) (R.apply r) (F.apply f) (C.apply c)).stack := by
    funext j
    fin_cases j <;> rfl
  exact (congrArg (fun st : Fin 6 → Word => (⟨q',st⟩ : Frame machine)) hs).symm ▸ .nil _

private def active (take : Bool) (state : Nat) : Fin 14 :=
  ⟨if take then (state+4)%14 else state%14,by split <;> omega⟩

private def scanning (take : Bool) (state : Fin 14) (i p saved out : Word) : Frame machine :=
  if take then frame state i p saved out [] else frame state i p out [] []

private theorem copyIds (take : Bool) (id tail p saved out : Word) :
    StackSteps machine (scanning take (active take 3) (StackLookup.field id++tail) p saved out)
      (StackLookup.field id).length
      (scanning take (active take 1) tail p saved ((StackLookup.field id).reverse++out)) := by
  induction id generalizing out with
  | nil =>
    cases take
    · exact step (I := .pop) (P := .keep) (R := .push false) (F := .keep) (C := .keep) rfl
    · exact step (I := .pop) (P := .keep) (R := .keep) (F := .push false) (C := .keep) rfl
  | cons b bs ih =>
    let rest := StackLookup.field bs++tail
    have a : StackSteps machine (scanning take (active take 3) (true::b::rest) p saved out) 1
        (scanning take (active take 4) (b::rest) p saved (true::out)) := by
      cases take
      · exact step (I := .pop) (P := .keep) (R := .push true) (F := .keep) (C := .keep) rfl
      · exact step (I := .pop) (P := .keep) (R := .keep) (F := .push true) (C := .keep) rfl
    have d : StackSteps machine (scanning take (active take 4) (b::rest) p saved (true::out)) 1
        (scanning take (active take 3) rest p saved (b::true::out)) := by
      cases take
      · exact step (I := .pop) (P := .keep) (R := .push b) (F := .keep) (C := .keep) rfl
      · exact step (I := .pop) (P := .keep) (R := .keep) (F := .push b) (C := .keep) rfl
    simpa [rest,StackLookup.field,List.reverse_cons,List.append_assoc,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]
      using a.trans (d.trans (ih (b::true::out)))

private theorem copyClause (take : Bool) (cl : NumClause) (tail p saved out : Word) :
    StackSteps machine (scanning take (active take 1) (signedClause cl++tail) p saved out)
      (signedClause cl).length (scanning take (if take then 9 else 0) tail p saved
        ((signedClause cl).reverse++out)) := by
  induction cl generalizing out with
  | nil =>
    cases take
    · exact step (I := .pop) (P := .keep) (R := .push false) (F := .keep) (C := .keep) rfl
    · exact step (I := .pop) (P := .keep) (R := .keep) (F := .push false) (C := .keep) rfl
  | cons l ls ih =>
    let rest := signedClause ls++tail
    let bytes := StackLookup.field l.2
    have a : StackSteps machine (scanning take (active take 1) (true::l.1::(bytes++rest)) p saved out) 1
        (scanning take (active take 2) (l.1::(bytes++rest)) p saved (true::out)) := by
      cases take
      · exact step (I := .pop) (P := .keep) (R := .push true) (F := .keep) (C := .keep) rfl
      · exact step (I := .pop) (P := .keep) (R := .keep) (F := .push true) (C := .keep) rfl
    have b : StackSteps machine (scanning take (active take 2) (l.1::(bytes++rest)) p saved (true::out)) 1
        (scanning take (active take 3) (bytes++rest) p saved (l.1::true::out)) := by
      cases take
      · exact step (I := .pop) (P := .keep) (R := .push l.1) (F := .keep) (C := .keep) rfl
      · exact step (I := .pop) (P := .keep) (R := .keep) (F := .push l.1) (C := .keep) rfl
    have h := (a.trans b).trans (copyIds take l.2 rest p saved (l.1::true::out))
    have all := h.trans (ih (bytes.reverse++l.1::true::out))
    have cost : 1+1+(StackLookup.field l.2).length+(signedClause ls).length =
        (signedClause (l::ls)).length := by
      simp only [signedClause,signedField,List.flatMap_cons,List.length_append,List.length_cons,List.length_nil]
      omega
    rw [cost] at all
    simpa [rest,bytes,signedClause,signedField,List.append_assoc,List.reverse_append,List.reverse_cons] using all

private theorem restorePrefix (tail pre found : Word) :
    StackSteps machine (frame 9 tail [] pre found []) (pre.length+1)
      (frame 10 (pre.reverse++tail) [] [] found []) := by
  induction pre generalizing tail with
  | nil => exact step (I := .keep) (P := .keep) (R := .keep) (F := .keep) (C := .keep) rfl
  | cons b bs ih =>
    have h := step (q := 9) (q' := 9) (i := tail) (p := []) (r := b::bs) (f := found) (c := [])
      (I := .push b) (P := .keep) (R := .pop) (F := .keep) (C := .keep) rfl
    simpa [List.reverse_cons,List.append_assoc,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using h.trans (ih (b::tail))

private theorem restoreClause (tail found out : Word) :
    StackSteps machine (frame 10 tail [] [] found out) (found.length+1)
      (frame 12 tail [] [] [] (found.reverse++out)) := by
  induction found generalizing out with
  | nil => exact step (I := .keep) (P := .keep) (R := .keep) (F := .keep) (C := .keep) rfl
  | cons b bs ih =>
    have h := step (q := 10) (q' := 10) (i := tail) (p := []) (r := []) (f := b::bs) (c := out)
      (I := .keep) (P := .keep) (R := .keep) (F := .pop) (C := .push b) rfl
    simpa [List.reverse_cons,List.append_assoc,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using h.trans (ih (b::out))

private theorem throughPrefix (pre : List NumClause) (c : NumClause) (post : List NumClause) (acc : Word) :
    ∃ t ≤ (signedStream pre).length+pre.length,
      StackSteps machine (frame 0 (signedStream (pre++c::post))
        (List.replicate pre.length true++[false]) acc [] []) t
        (frame 0 (signedStream (c::post)) [false] ((signedStream pre).reverse++acc) [] []) := by
  induction pre generalizing acc with
  | nil => exact ⟨0,by simp [signedStream],.nil _⟩
  | cons x xs ih =>
    let rem := signedStream (xs++c::post)
    let pos := List.replicate xs.length true++[false]
    have a := step (q := 0) (q' := 1) (i := signedClause x++rem) (p := true::pos) (r := acc) (f := []) (c := [])
      (I := .keep) (P := .pop) (R := .keep) (F := .keep) (C := .keep) rfl
    have b := copyClause false x rem pos [] acc
    obtain ⟨t,ht,h⟩ := ih ((signedClause x).reverse++acc)
    refine ⟨1+(signedClause x).length+t,?_,?_⟩
    · simp only [signedStream,List.flatMap_cons,List.length_append,List.length_cons] at ht ⊢
      omega
    · simpa [signedStream,rem,pos,List.replicate_succ,List.reverse_append,List.append_assoc] using
        (a.trans b).trans h

theorem remove_position (pre : List NumClause) (c : NumClause) (post : List NumClause) :
    ∃ t ≤ 2*(signedStream (pre++c::post)).length+pre.length+3,
      StackSteps machine (frame 0 (signedStream (pre++c::post))
        (List.replicate pre.length true++[false]) [] [] []) t
        (frame 12 (signedStream (pre++post)) [] [] [] (signedClause c)) := by
  obtain ⟨s,hs,h⟩ := throughPrefix pre c post []
  simp only [List.append_nil] at h
  let tail := signedStream post
  let preBits := (signedStream pre).reverse
  let bits := signedClause c
  have a := step (q := 0) (q' := 5) (i := bits++tail) (p := [false]) (r := preBits) (f := []) (c := [])
    (I := .keep) (P := .pop) (R := .keep) (F := .keep) (C := .keep) rfl
  have b := copyClause true c tail [] preBits []
  simp only [List.append_nil] at b
  have d := restorePrefix tail preBits bits.reverse
  have e := restoreClause (preBits.reverse++tail) bits.reverse []
  refine ⟨s+1+bits.length+(preBits.length+1)+(bits.reverse.length+1),?_,?_⟩
  · simp only [signedStream,List.flatMap_append,List.flatMap_cons,List.length_append] at hs ⊢
    dsimp [bits,preBits,signedStream]
    simp only [List.length_reverse]
    omega
  · simpa [bits,preBits,tail,signedStream,List.flatMap_append] using (((h.trans a).trans b).trans d).trans e

#print axioms remove_position
end WidthPaper.ReadTwo.Complete.StableCut
