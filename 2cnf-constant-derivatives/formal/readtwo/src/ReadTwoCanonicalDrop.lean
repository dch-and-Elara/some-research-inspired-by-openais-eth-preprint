import ReadTwoCanonicalDigits
import ReadTwoStackLookup
import ReadTwoStackNat

namespace WidthPaper.ReadTwo.StackCanonical

open StackLookup (regs ops)

set_option autoImplicit false
set_option maxHeartbeats 1700000

/-- Read one complete canonical numeric field, or reject. Software view of
the physical output. The caller gets the untouched suffix on success. -/
def dropCanonical (w : Word) : Option Word := do
  let (ds,tail) ← StackNat.readField w
  if canonical ds then some tail else none

def tagged (tail : Option Word) : Word := match tail with
  | none => [false]
  | some w => true::w

/-- A prefix tagged with the preceding stage's verdict. A malformed field
cannot enter the suffix-copy states. -/
def dropMachine : Machine where
  work := 3
  states := 10
  start := 0
  action q top :=
    let go (s : Fin 10) (a b c d : StackOp) := some (s,ops a b c d .keep)
    let reject := go 9 .keep (.push false) .keep .keep
    match q.val, top 0 with
    | 0, some true => go 1 .pop .keep .keep .keep
    | 1, some true => go 2 .pop .keep (.push true) .keep
    | 2, some true => go 2 .pop .keep (.push true) .keep
    | 2, some false => go 3 .pop .keep .keep .keep
    | 3, some b => go (if b then 4 else 5) .pop .keep .pop .keep
    | 4, some _ =>
      if (top 2).isNone then go 6 .keep .keep .keep .keep
      else go 4 .pop .keep .pop .keep
    | 4, none | 5, _ =>
      if (top 2).isNone then go 6 .keep .keep .keep .keep else reject
    | 6, some b => go 6 .pop .keep .keep (.push b)
    | 6, none => go 7 .keep .keep .keep .keep
    | 7, _ =>
      match top 3 with
      | some b => go 7 .keep (.push b) .keep .pop
      | none => go 9 .keep (.push true) .keep .keep
    | 9, _ => none
    | _, _ => reject

private def f (q : Fin 10) (i o ticks temp : Word) : Frame dropMachine := ⟨q,regs i o ticks temp []⟩

private theorem step {q q' : Fin 10} {i o ticks temp : Word} {a b c d : StackOp}
    (h : dropMachine.action q (fun j => (regs i o ticks temp [] j).head?) =
      some (q',ops a b c d .keep)) :
    StackSteps dropMachine (f q i o ticks temp) 1
      (f q' (a.apply i) (b.apply o) (c.apply ticks) (d.apply temp)) := by
  apply StackSteps.cons h
  have eq : (fun j => (ops a b c d .keep j).apply (regs i o ticks temp [] j)) =
      regs (a.apply i) (b.apply o) (c.apply ticks) (d.apply temp) [] := by
    funext j
    fin_cases j <;> rfl
  exact (congrArg (fun st : Fin 5 → Word => (⟨q',st⟩ : Frame dropMachine)) eq).symm ▸ .nil _

private theorem returnFail {q : Fin 10} {i ticks : Word}
    (h : dropMachine.action q (fun j => (regs i [] ticks [] [] j).head?) =
      some ((9 : Fin 10),ops .keep (.push false) .keep .keep .keep)) :
    dropMachine.Runs (f q i [] ticks []) 2 [false] := by
  exact (step (a := .keep) (b := .push false) (c := .keep) (d := .keep) h).run
    (Machine.Runs.halt (s := f 9 i [false] ticks []) rfl)

private theorem writeTail (temp out : Word) :
    dropMachine.Runs (f 7 [] out [] temp) (temp.length+2) (true::(temp.reverse++out)) := by
  induction temp generalizing out with
  | nil =>
    have hs := step (q := 7) (q' := 9) (i := []) (o := out) (ticks := []) (temp := [])
      (a := .keep) (b := .push true) (c := .keep) (d := .keep) rfl
    exact hs.run (Machine.Runs.halt (s := f 9 [] (true::out) [] []) rfl)
  | cons b bs ih =>
    have hs := step (q := 7) (q' := 7) (i := []) (o := out) (ticks := []) (temp := b::bs)
      (a := .keep) (b := .push b) (c := .keep) (d := .pop) rfl
    simpa [List.reverse_cons,List.append_assoc,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using hs.run (ih (b::out))

private theorem copy (i temp : Word) :
    dropMachine.Runs (f 6 i [] [] temp) (2*i.length+temp.length+3) (true::(temp.reverse++i)) := by
  induction i generalizing temp with
  | nil =>
    have hs := step (q := 6) (q' := 7) (i := []) (o := []) (ticks := []) (temp := temp)
      (a := .keep) (b := .keep) (c := .keep) (d := .keep) rfl
    simpa [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using hs.run (writeTail temp [])
  | cons b bs ih =>
    have hs := step (q := 6) (q' := 6) (i := b::bs) (o := []) (ticks := []) (temp := temp)
      (a := .pop) (b := .keep) (c := .keep) (d := .push b) rfl
    have hr := hs.run (ih (b::temp))
    have ht : 1+(2*bs.length+(b::temp).length+3) = 2*(b::bs).length+temp.length+3 := by simp; omega
    rw [ht] at hr
    simpa [List.reverse_cons,List.append_assoc] using hr

private theorem takeDigits (n : Nat) (i : Word) :
    ∃ time ≤ 2*i.length+4, dropMachine.Runs (f 4 i [] (List.replicate n true) []) time
      (if n ≤ i.length then true::i.drop n else [false]) := by
  induction n generalizing i with
  | zero =>
    have next : StackSteps dropMachine (f 4 i [] [] []) 1 (f 6 i [] [] []) := by
      cases i <;> exact step (a := .keep) (b := .keep) (c := .keep) (d := .keep) rfl
    exact ⟨1+(2*i.length+0+3),by omega,by simpa using next.run (copy i [])⟩
  | succ n ih =>
    cases i with
    | nil => exact ⟨2,by decide,by simpa using returnFail (q := 4) (i := []) (ticks := true::List.replicate n true) rfl⟩
    | cons b bs =>
      have hs := step (q := 4) (q' := 4) (i := b::bs) (o := []) (ticks := true::List.replicate n true) (temp := [])
        (a := .pop) (b := .keep) (c := .pop) (d := .keep) rfl
      obtain ⟨t,ht,hr⟩ := ih bs
      refine ⟨1+t,by simp; omega,?_⟩
      simpa [List.replicate_succ,List.drop_succ_cons] using hs.run hr

private theorem digitStart (n : Nat) (i : Word) :
    ∃ time ≤ 2*i.length+5,
      dropMachine.Runs (f 3 i [] (List.replicate (n+1) true) []) time
        (if n+1 ≤ i.length ∧ canonical (i.take (n+1)) = true then true::i.drop (n+1) else [false]) := by
  cases i with
  | nil =>
    have hr := returnFail (q := 3) (i := []) (ticks := List.replicate (n+1) true) rfl
    exact ⟨2,by decide,by simpa using hr⟩
  | cons b bs =>
    cases b
    · have hs := step (q := 3) (q' := 5) (i := false::bs) (o := [])
        (ticks := true::List.replicate n true) (temp := [])
        (a := .pop) (b := .keep) (c := .pop) (d := .keep) rfl
      cases n with
      | zero =>
        have start := step (q := 5) (q' := 6) (i := bs) (o := []) (ticks := []) (temp := [])
          (a := .keep) (b := .keep) (c := .keep) (d := .keep) rfl
        exact ⟨1+(1+(2*bs.length+0+3)),by simp; omega,by
          simpa [canonical] using hs.run (start.run (copy bs []))⟩
      | succ n =>
        have stop := returnFail (q := 5) (i := bs) (ticks := true::List.replicate n true) rfl
        refine ⟨3,by simp,?_⟩
        by_cases h : n+1 ≤ bs.length
        · have he : bs.take (n+1) ≠ [] := by
            intro hnil
            have hl := congrArg List.length hnil
            simp only [List.length_take,Nat.min_eq_left h,List.length_nil] at hl
            omega
          cases heq : bs.take (n+1) with
          | nil => exact (he heq).elim
          | cons d ds =>
            simpa [List.replicate_succ,List.take_succ_cons,heq,canonical] using hs.run stop
        · simpa [List.replicate_succ,h] using hs.run stop
    · have hs := step (q := 3) (q' := 4) (i := true::bs) (o := [])
        (ticks := true::List.replicate n true) (temp := [])
        (a := .pop) (b := .keep) (c := .pop) (d := .keep) rfl
      obtain ⟨t,ht,hr⟩ := takeDigits n bs
      refine ⟨1+t,by simp; omega,?_⟩
      cases k : bs.take n <;>
        simpa [List.replicate_succ,List.take_succ_cons,k,canonical,List.drop_succ_cons] using hs.run hr

private theorem prefixLoop (i : Word) (n : Nat) :
    ∃ time ≤ 2*i.length+6,
      dropMachine.Runs (f 2 i [] (List.replicate (n+1) true) []) time
        (tagged (do
          let (k,s) ← readPrefixLength i
          let len := k+(n+1)
          if len ≤ s.length ∧ canonical (s.take len) = true then some (s.drop len) else none)) := by
  induction i generalizing n with
  | nil =>
    exact ⟨2,by decide,returnFail rfl⟩
  | cons b bs ih =>
    cases b
    · have hs := step (q := 2) (q' := 3) (i := false::bs) (o := [])
        (ticks := List.replicate (n+1) true) (temp := [])
        (a := .pop) (b := .keep) (c := .keep) (d := .keep) rfl
      obtain ⟨t,ht,hr⟩ := digitStart n bs
      refine ⟨1+t,by simp; omega,?_⟩
      by_cases h : n+1 ≤ bs.length ∧ canonical (bs.take (n+1)) = true <;>
        simpa [h,readPrefixLength,tagged] using hs.run hr
    · have hs := step (q := 2) (q' := 2) (i := true::bs) (o := [])
        (ticks := List.replicate (n+1) true) (temp := [])
        (a := .pop) (b := .keep) (c := .push true) (d := .keep) rfl
      obtain ⟨t,ht,hr⟩ := ih (n+1)
      have hh : List.replicate (n+1+1) true = true::List.replicate (n+1) true := List.replicate_succ
      rw [hh] at hr
      refine ⟨1+t,by simp; omega,?_⟩
      cases hp : readPrefixLength bs with
      | none => simpa [readPrefixLength,hp,tagged] using hs.run hr
      | some p =>
        obtain ⟨k,s⟩ := p
        simpa [readPrefixLength,hp,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using hs.run hr

def dropProgram : Program := .primitive dropMachine

theorem dropProgram_runs (r : Option Word) :
    ∃ time ≤ 2*(tagged r).length+6,
      dropProgram.Runs (tagged r) time (tagged (r.bind dropCanonical)) := by
  have init (w : Word) : dropMachine.initial w = f 0 w [] [] [] := by
    apply congrArg (fun st : Fin 5 → Word => (⟨(0 : Fin 10),st⟩ : Frame dropMachine))
    funext j
    fin_cases j <;> rfl
  cases r with
  | none => exact ⟨2,by decide,.primitive ((init [false]).symm ▸ returnFail rfl)⟩
  | some w =>
    have hs := step (q := 0) (q' := 1) (i := true::w) (o := []) (ticks := []) (temp := [])
      (a := .pop) (b := .keep) (c := .keep) (d := .keep) rfl
    cases w with
    | nil =>
      exact ⟨3,by decide,.primitive ((init [true]).symm ▸ hs.run (returnFail rfl))⟩
    | cons b bs =>
      cases b
      · have stop := returnFail (q := 1) (i := false::bs) (ticks := []) rfl
        exact ⟨3,by simp [tagged],.primitive ((init _).symm ▸ by
          simpa [dropCanonical,StackNat.readField,readPrefixLength,canonical,tagged] using hs.run stop)⟩
      · have hs' := step (q := 1) (q' := 2) (i := true::bs) (o := []) (ticks := []) (temp := [])
          (a := .pop) (b := .keep) (c := .push true) (d := .keep) rfl
        obtain ⟨t,ht,hr⟩ := prefixLoop bs 0
        refine ⟨1+(1+t),by simp [tagged]; omega,.primitive ((init _).symm ▸ ?_)⟩
        have run := hs.run (hs'.run hr)
        cases e : readPrefixLength bs with
        | none => simpa [dropCanonical,StackNat.readField,readPrefixLength,e,tagged] using run
        | some p =>
          obtain ⟨n,tail⟩ := p
          by_cases h : n+1 ≤ tail.length <;>
            by_cases hc : canonical (tail.take (n+1)) = true <;>
            simpa [dropCanonical,StackNat.readField,readPrefixLength,e,tagged,h,hc] using run

private theorem dlen (r : Option Word) : (tagged (r.bind dropCanonical)).length ≤ (tagged r).length := by
  cases r with
  | none => rfl
  | some w =>
    unfold dropCanonical StackNat.readField
    cases hp : readPrefixLength w with
    | none => simp [hp,tagged]
    | some p =>
      obtain ⟨n,tail⟩ := p
      have tail_bound : ∀ (w : Word) (n : Nat) (tail : Word),
          readPrefixLength w = some (n,tail) → tail.length ≤ w.length := by
        intro w
        induction w with
        | nil => intro n tail h; simp [readPrefixLength] at h
        | cons b bs ih =>
          intro k t ht
          cases b
          · simp [readPrefixLength] at ht
            rcases ht with ⟨rfl,rfl⟩
            simp
          · cases ht' : readPrefixLength bs with
            | none => simp [readPrefixLength,ht'] at ht
            | some pr =>
              obtain ⟨l,rest⟩ := pr
              simp [readPrefixLength,ht'] at ht
              rcases ht with ⟨rfl,rfl⟩
              have h := ih _ _ ht'
              simp
              omega
      have hs := tail_bound _ _ _ hp
      by_cases h : n ≤ tail.length <;> by_cases h' : canonical (tail.take n) = true <;>
        simp [hp,h,h',tagged]; omega

def headerProgram : Program := .then (.then dropProgram dropProgram) dropProgram

/-- Three prefix-validation stages consume the actual three header fields.
A malformed field stays rejected across subsequent stages. -/
theorem headerProgram_runs (w : Word) :
    let first := (some w).bind dropCanonical
    let second := first.bind dropCanonical
    let third := second.bind dropCanonical
    ∃ t ≤ 6*w.length+26,
      headerProgram.Runs (true::w) t (tagged third) := by
  let first := (some w).bind dropCanonical
  let second := first.bind dropCanonical
  obtain ⟨a,ha,hr⟩ := dropProgram_runs (some w)
  obtain ⟨b,hb,hs⟩ := dropProgram_runs first
  obtain ⟨c,hc,ht⟩ := dropProgram_runs second
  have hl : (tagged first).length ≤ w.length+1 := dlen (some w)
  have hl' : (tagged second).length ≤ (tagged first).length := dlen first
  change a ≤ 2*(w.length+1)+6 at ha
  refine ⟨a+1+b+1+c,by omega,.then (.then hr hs) ht⟩

#print axioms headerProgram_runs
#print axioms dropProgram_runs
end WidthPaper.ReadTwo.StackCanonical
