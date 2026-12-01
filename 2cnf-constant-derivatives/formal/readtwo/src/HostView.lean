import StableCut

namespace WidthPaper.ReadTwo.Complete.HostView

open BodyMachine (signedField signedClause signedStream)
set_option autoImplicit false
set_option maxHeartbeats 3000000

/-- Project just the two key slots while retaining a signed copy. Both
streams are built by top-bit transitions of the original machine. -/
def machine : Machine where
  work := 3
  states := 15
  start := 0
  action q top :=
    let go (s : Fin 15) (i row saved out copy : StackOp) := some (s,![i,row,saved,out,copy])
    let take (s : Fin 15) (b : Bool) (row : StackOp) := go s .pop row (.push b) .keep .keep
    match q.val with
    | 0 | 1 | 2 =>
      match top 0 with
      | none => if q.val = 0 then go 10 .keep .keep .keep .keep .keep else none
      | some true => if q.val = 2 then none else take (if q.val = 0 then 3 else 4) true (.push true)
      | some false =>
        if q.val = 0 then take 9 false (.push false)
        else if q.val = 1 then take 0 false (.push false) else take 0 false .keep
    | 9 => go 0 .keep (.push false) .keep .keep .keep
    | 3 | 4 =>
      match top 0 with
      | none => none
      | some b => take (if q.val = 3 then 5 else 6) b .keep
    | 5 | 6 =>
      match top 0 with
      | none => none
      | some b => take (if b then (if q.val = 5 then 7 else 8) else (if q.val = 5 then 1 else 2)) b (.push b)
    | 7 | 8 =>
      match top 0 with
      | none => none
      | some b => take (if q.val = 7 then 5 else 6) b (.push b)
    | 10 =>
      match top 1 with
      | some b => go 10 .keep .pop .keep (.push b) .keep
      | none => go 11 .keep .keep .keep .keep .keep
    | 11 =>
      match top 2 with
      | some b => go 11 .keep .keep .pop .keep (.push b)
      | none => go 12 .keep .keep .keep .keep .keep
    | _ => none

def frame (s : Fin 15) (i row saved out copy : Word) : Frame machine := ⟨s,![i,row,saved,out,copy]⟩

private theorem step {q s : Fin 15} {i a b o c : Word} {I A B O C : StackOp}
    (h : machine.action q (fun k => ((frame q i a b o c).stack k).head?) =
      some (s,![I,A,B,O,C])) :
    StackSteps machine (frame q i a b o c) 1 (frame s (I.apply i) (A.apply a)
      (B.apply b) (O.apply o) (C.apply c)) := by
  apply StackSteps.cons h
  have eq : (fun k => (![I,A,B,O,C] k).apply ((frame q i a b o c).stack k)) =
      (frame s (I.apply i) (A.apply a) (B.apply b) (O.apply o) (C.apply c)).stack := by
    funext k
    fin_cases k <;> rfl
  exact (congrArg (fun st : Fin 5 → Word => (⟨s,st⟩ : Frame machine)) eq).symm ▸ .nil _

private theorem field (first : Bool) (id tail row saved : Word) :
    let bytes := StackLookup.field id
    StackSteps machine (frame (if first then 5 else 6) (bytes++tail) row saved [] [])
      bytes.length (frame (if first then 1 else 2) tail (bytes.reverse++row) (bytes.reverse++saved) [] []) := by
  induction id generalizing row saved with
  | nil =>
    cases first <;> exact step (I := .pop) (A := .push false) (B := .push false) (O := .keep) (C := .keep) rfl
  | cons b bs ih =>
    let rest := StackLookup.field bs++tail
    have a : StackSteps machine (frame (if first then 5 else 6) (true::b::rest) row saved [] []) 1
        (frame (if first then 7 else 8) (b::rest) (true::row) (true::saved) [] []) := by
      cases first <;> exact step (I := .pop) (A := .push true) (B := .push true) (O := .keep) (C := .keep) rfl
    have h : StackSteps machine (frame (if first then 7 else 8) (b::rest) (true::row) (true::saved) [] []) 1
        (frame (if first then 5 else 6) rest (b::true::row) (b::true::saved) [] []) := by
      cases first <;> exact step (I := .pop) (A := .push b) (B := .push b) (O := .keep) (C := .keep) rfl
    simpa [StackLookup.field,rest,List.reverse_cons,List.append_assoc,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]
      using a.trans (h.trans (ih (b::true::row) (b::true::saved)))

private theorem literal (first : Bool) (l : NumLiteral) (tail a b : Word) :
    StackSteps machine (frame (if first then 0 else 1) (signedField l++tail) a b [] [])
      (signedField l).length (frame (if first then 1 else 2) tail
        ((Scan.slotWord (some l.2)).reverse++a) ((signedField l).reverse++b) [] []) := by
  let rest := StackLookup.field l.2++tail
  have h : StackSteps machine (frame (if first then 0 else 1) (true::l.1::rest) a b [] []) 1
      (frame (if first then 3 else 4) (l.1::rest) (true::a) (true::b) [] []) := by
    cases first <;> exact step (I := .pop) (A := .push true) (B := .push true) (O := .keep) (C := .keep) rfl
  have h' : StackSteps machine (frame (if first then 3 else 4) (l.1::rest) (true::a) (true::b) [] []) 1
      (frame (if first then 5 else 6) rest (true::a) (l.1::true::b) [] []) := by
    cases first <;> exact step (I := .pop) (A := .keep) (B := .push l.1) (O := .keep) (C := .keep) rfl
  have run := h.trans (h'.trans (field first l.2 tail (true::a) (l.1::true::b)))
  simpa [rest,signedField,Scan.slotWord,List.reverse_cons,List.append_assoc,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using run

private theorem clause (c : NumClause) (hc : c.length ≤ 2) (tail a b : Word) :
    ∃ t ≤ (signedClause c).length+1,
      StackSteps machine (frame 0 (signedClause c++tail) a b [] []) t
        (frame 0 tail ((Scan.rowWord (slots c)).reverse++a) ((signedClause c).reverse++b) [] []) := by
  have end₀ (a b : Word) := step (q := 0) (s := 9) (i := false::tail) (a := a) (b := b) (o := []) (c := [])
    (I := .pop) (A := .push false) (B := .push false) (O := .keep) (C := .keep) rfl
  have pad (a b : Word) := step (q := 9) (s := 0) (i := tail) (a := a) (b := b) (o := []) (c := [])
    (I := .keep) (A := .push false) (B := .keep) (O := .keep) (C := .keep) rfl
  have end₁ (a b : Word) := step (q := 1) (s := 0) (i := false::tail) (a := a) (b := b) (o := []) (c := [])
    (I := .pop) (A := .push false) (B := .push false) (O := .keep) (C := .keep) rfl
  have end₂ (a b : Word) := step (q := 2) (s := 0) (i := false::tail) (a := a) (b := b) (o := []) (c := [])
    (I := .pop) (A := .keep) (B := .push false) (O := .keep) (C := .keep) rfl
  obtain _ | ⟨l,_ | ⟨r,_ | ⟨v,vs⟩⟩⟩ := c
  · exact ⟨2,by decide,(end₀ a b).trans (pad _ _)⟩
  · have h := literal true l (false::tail) a b
    refine ⟨(signedField l).length+1,by simp [signedClause],?_⟩
    simpa [signedClause,slots,Scan.rowWord,Scan.slotWord,List.reverse_append,List.append_assoc] using h.trans (end₁ _ _)
  · have h := literal true l (signedField r++false::tail) a b
    have h' := literal false r (false::tail) ((Scan.slotWord (some l.2)).reverse++a) ((signedField l).reverse++b)
    refine ⟨(signedField l).length+((signedField r).length+1),by simp [signedClause],?_⟩
    simpa [signedClause,slots,Scan.rowWord,Scan.slotWord,List.reverse_append,List.append_assoc] using h.trans (h'.trans (end₂ _ _))
  · simp at hc

theorem project (cs : List NumClause) (arity : ∀ c ∈ cs, c.length ≤ 2) (a b : Word) :
    ∃ t ≤ (signedStream cs).length+cs.length,
      StackSteps machine (frame 0 (signedStream cs) a b [] []) t
        (frame 0 [] ((Scan.rowStream (cs.map slots)).reverse++a) ((signedStream cs).reverse++b) [] []) := by
  induction cs generalizing a b with
  | nil => exact ⟨0,by simp [signedStream],.nil _⟩
  | cons x cs ih =>
    obtain ⟨u,hu,hr⟩ := clause x (arity x (by simp)) (signedStream cs) a b
    obtain ⟨v,hv,hs⟩ := ih (fun c hc => arity c (by simp [hc])) _ _
    refine ⟨u+v,?_,?_⟩
    · simp only [signedStream,List.flatMap_cons,List.length_append,List.length_cons] at hv ⊢
      omega
    · simpa [signedStream,Scan.rowStream,List.reverse_append,List.append_assoc] using hr.trans hs

theorem finishProject (row saved a b : Word) :
    StackSteps machine (frame 10 [] row saved a b) (row.length+saved.length+2)
      (frame 12 [] [] [] (row.reverse++a) (saved.reverse++b)) := by
  have copy (saved a b : Word) : StackSteps machine (frame 11 [] [] saved a b) (saved.length+1)
      (frame 12 [] [] [] a (saved.reverse++b)) := by
    induction saved generalizing b with
    | nil => exact step (I := .keep) (A := .keep) (B := .keep) (O := .keep) (C := .keep) rfl
    | cons x xs ih =>
      have h := step (q := 11) (s := 11) (i := []) (a := []) (b := x::xs) (o := a) (c := b)
        (I := .keep) (A := .keep) (B := .pop) (O := .keep) (C := .push x) rfl
      simpa [List.reverse_cons,List.append_assoc,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using h.trans (ih (x::b))
  induction row generalizing a with
  | nil =>
    have h := step (q := 10) (s := 11) (i := []) (a := []) (b := saved) (o := a) (c := b)
      (I := .keep) (A := .keep) (B := .keep) (O := .keep) (C := .keep) rfl
    simpa [Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using h.trans (copy saved a b)
  | cons x xs ih =>
    have h := step (q := 10) (s := 10) (i := []) (a := x::xs) (b := saved) (o := a) (c := b)
      (I := .keep) (A := .pop) (B := .keep) (O := .push x) (C := .keep) rfl
    simpa [List.reverse_cons,List.append_assoc,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using h.trans (ih (x::a))

theorem prepare (key : Word) (cs : List NumClause) (a : ∀ c ∈ cs, c.length ≤ 2) :
    ∃ t ≤ 2*(signedStream cs).length+(Scan.setup key (cs.map slots)).length+cs.length+3,
      StackSteps machine (frame 0 (signedStream cs) (StackLookup.field key).reverse [] [] []) t
        (frame 12 [] [] [] (Scan.setup key (cs.map slots)) (signedStream cs)) := by
  obtain ⟨t,ht,h⟩ := project cs a (StackLookup.field key).reverse []
  simp only [List.append_nil] at h
  let row := (Scan.rowStream (cs.map slots)).reverse++(StackLookup.field key).reverse
  let saved := (signedStream cs).reverse
  have close := step (q := 0) (s := 10) (i := []) (a := row) (b := saved) (o := []) (c := [])
    (I := .keep) (A := .keep) (B := .keep) (O := .keep) (C := .keep) rfl
  refine ⟨t+1+(row.length+saved.length+2),?_,?_⟩
  · simp only [row,saved,Scan.setup,List.length_append,List.length_reverse]
    omega
  · simpa [row,saved,Scan.setup,List.reverse_append] using (h.trans close).trans (finishProject row saved [] [])

#print axioms prepare
end WidthPaper.ReadTwo.Complete.HostView
