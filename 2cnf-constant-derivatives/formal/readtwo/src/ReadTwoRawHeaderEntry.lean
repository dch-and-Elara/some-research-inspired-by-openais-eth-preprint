import ReadTwoCanonicalDrop

namespace WidthPaper.ReadTwo.StackCanonical

set_option autoImplicit false

open StackLookup (regs ops)

private theorem exposePrefix (w : Word) (n : Nat) (tail : Word)
    (h : readPrefixLength w = some (n,tail)) : w = List.replicate n true++false::tail := by
  induction w generalizing n tail with
  | nil => simp [readPrefixLength] at h
  | cons b bs ih =>
    cases b
    · simp [readPrefixLength] at h
      rcases h with ⟨rfl,rfl⟩
      rfl
    · cases e : readPrefixLength bs with
      | none => simp [readPrefixLength,e] at h
      | some p =>
        obtain ⟨k,s⟩ := p
        simp [readPrefixLength,e] at h
        rcases h with ⟨rfl,rfl⟩
        rw [ih k s e]
        rfl

theorem dropCanonical_some (w tail : Word) :
    dropCanonical w = some tail ↔ ∃ n, w = natWord n++tail := by
  constructor
  · intro h
    cases hp : readPrefixLength w with
    | none => simp [dropCanonical,StackNat.readField,hp] at h
    | some p =>
      obtain ⟨n,s⟩ := p
      by_cases hfit : n ≤ s.length
      · by_cases hc : canonical (s.take n) = true
        · have ht : s.drop n = tail := by simpa [dropCanonical,StackNat.readField,hp,hfit,hc] using h
          subst tail
          let ds := StackHeader.payload (readDigits 0 (s.take n))
          have he : ds = s.take n := ((canonical_payload_iff _).mp hc).symm
          have hn : ds.length = n := by rw [he,List.length_take,Nat.min_eq_left hfit]
          refine ⟨readDigits 0 (s.take n),?_⟩
          rw [exposePrefix w n s hp]
          change List.replicate n true++false::s = (List.replicate ds.length true++[false]++ds)++s.drop n
          simp only [List.append_assoc,List.singleton_append]
          rw [hn,he,List.cons_append,List.take_append_drop]
        · simp [dropCanonical,StackNat.readField,hp,hfit,hc] at h
      · simp [dropCanonical,StackNat.readField,hp,hfit] at h
  · rintro ⟨n,rfl⟩
    let ds := StackHeader.payload n
    have inWord : natWord n++tail = List.replicate ds.length true++false::(ds++tail) := by
      simp [natWord,ds,StackHeader.payload,List.append_assoc]
    rw [inWord]
    simp [dropCanonical,StackNat.readField,readPrefixLength_encoded,ds,payload_canonical]

def headers (w : Word) : Option Word :=
  ((dropCanonical w).bind dropCanonical).bind dropCanonical

theorem headers_some (w body : Word) :
    headers w = some body ↔ ∃ n k c, w = natWord n++natWord k++natWord c++body := by
  constructor
  · intro h
    cases h0 : dropCanonical w with
    | none => simp [headers,h0] at h
    | some t =>
      cases h1 : dropCanonical t with
      | none => simp [headers,h0,h1] at h
      | some u =>
        have h2 : dropCanonical u = some body := by simpa [headers,h0,h1] using h
        obtain ⟨n,hn⟩ := (dropCanonical_some _ _).mp h0
        obtain ⟨k,hk⟩ := (dropCanonical_some _ _).mp h1
        obtain ⟨c,hc⟩ := (dropCanonical_some _ _).mp h2
        exact ⟨n,k,c,by simp [hn,hk,hc,List.append_assoc]⟩
  · rintro ⟨n,k,c,rfl⟩
    have h0 := (dropCanonical_some (natWord n++(natWord k++(natWord c++body))) _).mpr ⟨n,rfl⟩
    have h1 := (dropCanonical_some (natWord k++(natWord c++body)) _).mpr ⟨k,rfl⟩
    have h2 := (dropCanonical_some (natWord c++body) _).mpr ⟨c,rfl⟩
    simp [headers,List.append_assoc,h0,h1,h2]

private def marker : Machine where
  work := 3
  states := 3
  start := 0
  action q top :=
    match q.val with
    | 0 =>
      match top 0 with
      | some b => some (0,ops .pop .keep (.push b) .keep .keep)
      | none => some (1,ops .keep .keep .keep .keep .keep)
    | 1 =>
      match top 2 with
      | some b => some (1,ops .keep (.push b) .pop .keep .keep)
      | none => some (2,ops .keep (.push true) .keep .keep .keep)
    | _ => none

private def frame (s : Fin 3) (i o temp : Word) : Frame marker := ⟨s,regs i o temp [] []⟩

private theorem step {q q' : Fin 3} {i o temp : Word} {a b c : StackOp}
    (h : marker.action q (fun j => (regs i o temp [] [] j).head?) =
      some (q',ops a b c .keep .keep)) :
    StackSteps marker (frame q i o temp) 1 (frame q' (a.apply i) (b.apply o) (c.apply temp)) := by
  apply StackSteps.cons h
  have eq : (fun j => (ops a b c .keep .keep j).apply (regs i o temp [] [] j)) =
      regs (a.apply i) (b.apply o) (c.apply temp) [] [] := by
    funext j
    fin_cases j <;> rfl
  exact (congrArg (fun st : Fin 5 → Word => (⟨q',st⟩ : Frame marker)) eq).symm ▸ .nil _

private theorem markerOut (temp out : Word) :
    marker.Runs (frame 1 [] out temp) (temp.length+2) (true::(temp.reverse++out)) := by
  induction temp generalizing out with
  | nil =>
    have h := step (q := 1) (q' := 2) (i := []) (o := out) (temp := [])
      (a := .keep) (b := .push true) (c := .keep) rfl
    exact h.run (Machine.Runs.halt (s := frame 2 [] (true::out) []) rfl)
  | cons b bs ih =>
    have h := step (q := 1) (q' := 1) (i := []) (o := out) (temp := b::bs)
      (a := .keep) (b := .push b) (c := .pop) rfl
    simpa [List.reverse_cons,List.append_assoc,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using h.run (ih (b::out))

private theorem markerIn (w temp : Word) :
    marker.Runs (frame 0 w [] temp) (2*w.length+temp.length+3) (true::(temp.reverse++w)) := by
  induction w generalizing temp with
  | nil =>
    have h := step (q := 0) (q' := 1) (i := []) (o := []) (temp := temp)
      (a := .keep) (b := .keep) (c := .keep) rfl
    simpa [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using h.run (markerOut temp [])
  | cons b bs ih =>
    have h := step (q := 0) (q' := 0) (i := b::bs) (o := []) (temp := temp)
      (a := .pop) (b := .keep) (c := .push b) rfl
    have run := h.run (ih (b::temp))
    have time : 1+(2*bs.length+(b::temp).length+3) = 2*(b::bs).length+temp.length+3 := by simp; omega
    rw [time] at run
    simpa [List.reverse_cons,List.append_assoc] using run

def rawHeaderProgram : Program := .then (.primitive marker) headerProgram

theorem rawHeaderProgram_runs (w : Word) :
    ∃ t ≤ 8*w.length+30, rawHeaderProgram.Runs w t (tagged (headers w)) := by
  have init : marker.initial w = frame 0 w [] [] := by
    apply congrArg (fun st : Fin 5 → Word => (⟨(0 : Fin 3),st⟩ : Frame marker))
    funext j
    fin_cases j <;> rfl
  have run : marker.Runs (marker.initial w) (2*w.length+3) (true::w) := by
    rw [init]
    simpa using markerIn w []
  obtain ⟨t,ht,hr⟩ := headerProgram_runs w
  exact ⟨2*w.length+3+1+t,by omega,.then (.primitive run) hr⟩

/-- A malformed header makes either target impossible, and the actual raw
header program returns false before examining any 2CNF semantics. -/
theorem malformed_header_rejects_both (w : Word) (bad : headers w = none) (target : Bool) :
    ∃ t ≤ 8*w.length+30, rawHeaderProgram.Runs w t [false] ∧
      ¬ RawReadTwoLanguage (bit target) w := by
  obtain ⟨t,ht,hr⟩ := rawHeaderProgram_runs w
  rw [bad] at hr
  refine ⟨t,ht,hr,?_⟩
  rintro ⟨x,hx,_,_⟩
  let body := x.clauses.flatMap (listWord literalWord)
  have he : headers w = some body :=
    (headers_some _ _).mpr ⟨x.n,x.budget,x.clauses.length,by
      rw [← hx]
      simp [Raw2CNF.word,listWord,body,List.append_assoc]⟩
  rw [bad] at he
  contradiction

#print axioms malformed_header_rejects_both
#print axioms headers_some
#print axioms rawHeaderProgram_runs
end WidthPaper.ReadTwo.StackCanonical
