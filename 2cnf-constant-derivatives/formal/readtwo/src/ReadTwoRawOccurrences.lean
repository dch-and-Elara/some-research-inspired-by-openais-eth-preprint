import ReadTwoStackLookup

namespace WidthPaper.ReadTwo.StackOccurrences

open StackLookup

set_option autoImplicit false
set_option maxHeartbeats 1500000

abbrev Count := Fin 3

def bump (k : Count) (equal : Bool) : Count :=
  if equal then ⟨min 2 (k.val+1), by omega⟩ else k

private def tag (k : Count) (same : Bool) : Fin 22 :=
  ⟨6+2*k.val+same.toNat, by have := k.isLt; cases same <;> simp <;> omega⟩

private def digit (k : Count) (same : Bool) : Fin 22 :=
  ⟨12+2*k.val+same.toNat, by have := k.isLt; cases same <;> simp <;> omega⟩

private def restore (k : Count) : Fin 22 := ⟨18+k.val, by have := k.isLt; omega⟩

-- Registers: input, output, query, query prefix, reversed scanned rows.
def machine : Machine where
  work := 3
  states := 22
  start := 0
  action q top :=
    let fail := some ((21 : Fin 22),ops .keep (.push false) .keep .keep .keep)
    if h : q.val < 6 then
      match q.val, top 0 with
      | 0, none => some (21,ops .keep (.push true) .keep .keep .keep)
      | 0, some true => some (1,ops .pop .keep .keep .keep .keep)
      | 0, some false => some (2,ops .pop .keep .keep .keep .keep)
      | 1, some b => some (0,ops .pop .keep .keep (.push b) .keep)
      | 2, _ =>
        match top 3 with
        | some b => some (2,ops .keep .keep (.push b) .pop .keep)
        | none => some (tag 0 true,ops .keep .keep .keep .keep .keep)
      | 3, _ =>
        if (top 2).isNone then some (4,ops .keep .keep .keep .keep .keep)
        else some (3,ops .keep .keep .pop .keep .keep)
      | 4, _ =>
        match top 4 with
        | some b => some (4,ops (.push b) .keep .keep .keep .pop)
        | none => some (0,ops .keep .keep .keep .keep .keep)
      | _, _ => fail
    else if h' : q.val < 12 then
      let k : Count := ⟨(q.val-6)/2, by omega⟩
      let same := q.val%2 == 1
      match top 0 with
      | none => if k.val = 2 then fail else some (3,ops .keep .keep .keep .keep .keep)
      | some true => some (digit k same,ops .pop .keep .keep .keep (.push true))
      | some false =>
        some (restore (bump k (same && (top 2).isNone)),ops .pop .keep .keep .keep (.push false))
    else if h'' : q.val < 18 then
      let k : Count := ⟨(q.val-12)/2, by omega⟩
      let same := q.val%2 == 1
      match top 0, top 2 with
      | some b, some c => some (tag k (same && (b == c)),ops .pop .keep .pop (.push c) (.push b))
      | some b, none => some (tag k false,ops .pop .keep .keep .keep (.push b))
      | _, _ => fail
    else if hr : q.val < 21 then
      let k : Count := ⟨q.val-18, by omega⟩
      match top 3 with
      | some b => some (q,ops .keep .keep (.push b) .pop .keep)
      | none => some (tag k true,ops .keep .keep .keep .keep .keep)
    else none

def frame (s : Fin 22) (i o q p r : Word) : Frame machine := ⟨s,regs i o q p r⟩

private theorem step {s s' : Fin 22} {i o q p r : Word} {a b c d e : StackOp}
    (h : machine.action s (fun j => (regs i o q p r j).head?) = some (s',ops a b c d e)) :
    StackSteps machine (frame s i o q p r) 1
      (frame s' (a.apply i) (b.apply o) (c.apply q) (d.apply p) (e.apply r)) := by
  apply StackSteps.cons h
  have eq : (fun j => (ops a b c d e j).apply (regs i o q p r j)) =
      regs (a.apply i) (b.apply o) (c.apply q) (d.apply p) (e.apply r) := by
    funext j
    fin_cases j <;> rfl
  change StackSteps machine
    (⟨s',fun j => (ops a b c d e j).apply (regs i o q p r j)⟩ : Frame machine) 0 _
  exact (congrArg (fun st : Fin 5 → Word => (⟨s',st⟩ : Frame machine)) eq).symm ▸ .nil _

def keysWord (keys : List Word) : Word := keys.flatMap field

private theorem loadReverse (keys : Word) (rev query : Word) :
    StackSteps machine (frame 2 keys [] query rev []) (rev.length+1)
      (frame (tag 0 true) keys [] (rev.reverse++query) [] []) := by
  induction rev generalizing query with
  | nil =>
    exact step (a := .keep) (b := .keep) (c := .keep) (d := .keep) (e := .keep) rfl
  | cons b bs ih =>
    have h := step (s := 2) (s' := 2) (i := keys) (o := []) (q := query)
      (p := b::bs) (r := []) (a := .keep) (b := .keep) (c := .push b) (d := .pop) (e := .keep) rfl
    simpa [List.reverse_cons,List.append_assoc,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using h.trans (ih (b::query))

private theorem load (key tail rev : Word) :
    StackSteps machine (frame 0 (field key++tail) [] [] rev []) (3*key.length+2+rev.length)
      (frame (tag 0 true) tail [] (rev.reverse++key) [] []) := by
  induction key generalizing rev with
  | nil =>
    have h := step (s := 0) (s' := 2) (i := false::tail) (o := []) (q := [])
      (p := rev) (r := []) (a := .pop) (b := .keep) (c := .keep) (d := .keep) (e := .keep) rfl
    have rr := h.trans (loadReverse tail rev [])
    simpa [field,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using rr
  | cons b bs ih =>
    have h := step (s := 0) (s' := 1) (i := true::b::(field bs++tail)) (o := []) (q := [])
      (p := rev) (r := []) (a := .pop) (b := .keep) (c := .keep) (d := .keep) (e := .keep) rfl
    have h' := step (s := 1) (s' := 0) (i := b::(field bs++tail)) (o := []) (q := [])
      (p := rev) (r := []) (a := .pop) (b := .keep) (c := .keep) (d := .push b) (e := .keep) rfl
    have rr := h.trans (h'.trans (ih (b::rev)))
    have cost : 1+(1+(3*bs.length+2+(b::rev).length)) = 3*(b::bs).length+2+rev.length := by simp; omega
    rw [cost] at rr
    simpa [field,List.reverse_cons,List.append_assoc] using rr

private theorem restoreQuery (k : Count) (tail q pref rev : Word) :
    StackSteps machine (frame (restore k) tail [] q pref rev) (pref.length+1)
      (frame (tag k true) tail [] (pref.reverse++q) [] rev) := by
  induction pref generalizing q with
  | nil =>
    apply step (a := .keep) (b := .keep) (c := .keep) (d := .keep) (e := .keep)
    fin_cases k <;> rfl
  | cons b bs ih =>
    have h : StackSteps machine (frame (restore k) tail [] q (b::bs) rev) 1
        (frame (restore k) tail [] (b::q) bs rev) := by
      apply step (a := .keep) (b := .keep) (c := .push b) (d := .pop) (e := .keep)
      fin_cases k <;> rfl
    simpa [List.reverse_cons,List.append_assoc,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using h.trans (ih (b::q))

private theorem compareKey (k : Count) (same : Bool) (key q tail pref rev : Word) :
    ∃ t ≤ 3*key.length+pref.length+2,
    StackSteps machine (frame (tag k same) (field key++tail) [] q pref rev) t
      (frame (tag (bump k (same && (key == q))) true) tail [] (pref.reverse++q) [] ((field key).reverse++rev)) := by
  induction key generalizing same q pref rev with
  | nil =>
    have h : StackSteps machine (frame (tag k same) (false::tail) [] q pref rev) 1
        (frame (restore (bump k (same && q.isEmpty))) tail [] q pref (false::rev)) := by
      apply step (a := .pop) (b := .keep) (c := .keep) (d := .keep) (e := .push false)
      fin_cases k <;> cases same <;> cases q <;> rfl
    refine ⟨1+(pref.length+1),by simp; omega,?_⟩
    simpa [field,List.isEmpty_iff] using h.trans (restoreQuery (bump k (same && q.isEmpty)) tail q pref (false::rev))
  | cons b bs ih =>
    let suffix := field bs++tail
    have h : StackSteps machine (frame (tag k same) (true::b::suffix) [] q pref rev) 1
        (frame (digit k same) (b::suffix) [] q pref (true::rev)) := by
      apply step (a := .pop) (b := .keep) (c := .keep) (d := .keep) (e := .push true)
      fin_cases k <;> cases same <;> rfl
    cases q with
    | nil =>
      have h' : StackSteps machine (frame (digit k same) (b::suffix) [] [] pref (true::rev)) 1
          (frame (tag k false) suffix [] [] pref (b::true::rev)) := by
        apply step (a := .pop) (b := .keep) (c := .keep) (d := .keep) (e := .push b)
        fin_cases k <;> cases same <;> rfl
      obtain ⟨t,ht,hr⟩ := ih false [] pref (b::true::rev)
      refine ⟨1+(1+t),by simp only [List.length_cons]; omega,?_⟩
      simpa [field,suffix,List.reverse_cons,List.append_assoc] using h.trans (h'.trans hr)
    | cons c cs =>
      have h' : StackSteps machine (frame (digit k same) (b::suffix) [] (c::cs) pref (true::rev)) 1
          (frame (tag k (same && (b == c))) suffix [] cs (c::pref) (b::true::rev)) := by
        apply step (a := .pop) (b := .keep) (c := .pop) (d := .push c) (e := .push b)
        fin_cases k <;> cases same <;> rfl
      obtain ⟨t,ht,hr⟩ := ih (same && (b == c)) cs (c::pref) (b::true::rev)
      refine ⟨1+(1+t),by simp only [List.length_cons] at *; omega,?_⟩
      simpa [field,suffix,List.reverse_cons,List.append_assoc,Bool.and_assoc] using h.trans (h'.trans hr)

private def capped (k : Count) (n : Nat) : Count := ⟨min 2 (k.val+n), by omega⟩

private theorem capped_cons (k : Count) (q key : Word) (keys : List Word) :
    capped (bump k (key == q)) (keys.count q) = capped k ((key::keys).count q) := by
  apply Fin.ext
  simp only [capped,bump,List.count_cons]
  cases key == q <;> simp; omega

private theorem scan (keys : List Word) (k : Count) (q rev : Word) :
    ∃ t ≤ 3*(keysWord keys).length,
      StackSteps machine (frame (tag k true) (keysWord keys) [] q [] rev) t
        (frame (tag (capped k (keys.count q)) true) [] [] q [] ((keysWord keys).reverse++rev)) := by
  induction keys generalizing k rev with
  | nil =>
    have hk : capped k 0 = k := Fin.ext (by simp [capped]; omega)
    simp [keysWord,hk]
    exact .nil _
  | cons key keys ih =>
    obtain ⟨a,ha,hr⟩ := compareKey k true key q (keysWord keys) [] rev
    obtain ⟨b,hb,hs⟩ := ih (bump k (key == q)) ((field key).reverse++rev)
    simp only [Bool.true_and,List.reverse_nil,List.nil_append] at hr
    have hs' := hr.trans hs
    rw [capped_cons] at hs'
    refine ⟨a+b, ?_, ?_⟩
    · have len : ∀ k : Word, (field k).length = 2*k.length+1 := by
        intro k
        induction k with
        | nil => rfl
        | cons x k ih => simp [field,ih]; omega
      simp only [keysWord,List.flatMap_cons,List.length_append,len]
      simp only [List.length_nil,Nat.add_zero] at ha
      change b ≤ 3*(keys.flatMap field).length at hb
      omega
    · simpa [keysWord,List.reverse_append,List.append_assoc] using hs'

private theorem rewindInput (acc input : Word) :
    StackSteps machine (frame 4 input [] [] [] acc) (acc.length+1)
      (frame 0 (acc.reverse++input) [] [] [] []) := by
  induction acc generalizing input with
  | nil => exact step (a := .keep) (b := .keep) (c := .keep) (d := .keep) (e := .keep) rfl
  | cons b bs ih =>
    have h := step (s := 4) (s' := 4) (i := input) (o := []) (q := []) (p := []) (r := b::bs)
      (a := .push b) (b := .keep) (c := .keep) (d := .keep) (e := .pop) rfl
    simpa [List.reverse_cons,List.append_assoc,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using h.trans (ih (b::input))

private theorem clearQuery (q acc : Word) :
    StackSteps machine (frame 3 [] [] q [] acc) (q.length+acc.length+2)
      (frame 0 acc.reverse [] [] [] []) := by
  induction q with
  | nil =>
    have h := step (s := 3) (s' := 4) (i := []) (o := []) (q := []) (p := []) (r := acc)
      (a := .keep) (b := .keep) (c := .keep) (d := .keep) (e := .keep) rfl
    simpa [Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using h.trans (rewindInput acc [])
  | cons b bs ih =>
    have h := step (s := 3) (s' := 3) (i := []) (o := []) (q := b::bs) (p := []) (r := acc)
      (a := .keep) (b := .keep) (c := .pop) (d := .keep) (e := .keep) rfl
    simpa [Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using h.trans ih

/-- Triples are detected by scanning later keys from each occurrence. -/
def accept : List Word → Bool
  | [] => true
  | k::ks => decide (ks.count k < 2) && accept ks

private theorem accept_iff (keys : List Word) :
    accept keys = true ↔ ∀ q, keys.count q ≤ 2 := by
  induction keys with
  | nil => simp [accept]
  | cons k ks ih =>
    simp only [accept,Bool.and_eq_true,decide_eq_true_eq,ih]
    constructor
    · rintro ⟨head,tail⟩ q
      by_cases h : k = q
      · subst q
        simp
        omega
      · simpa [List.count_cons,h] using tail q
    · intro all
      have h := all k
      simp at h
      refine ⟨by omega,fun q => ?_⟩
      have hq := all q
      simp only [List.count_cons] at hq
      split at hq <;> omega

private theorem run_loop (keys : List Word) :
    ∃ t ≤ 12*(keysWord keys).length^2+2,
      machine.Runs (frame 0 (keysWord keys) [] [] [] []) t [accept keys] := by
  induction keys with
  | nil =>
    have h := step (s := 0) (s' := 21) (i := []) (o := []) (q := []) (p := []) (r := [])
      (a := .keep) (b := .push true) (c := .keep) (d := .keep) (e := .keep) rfl
    exact ⟨2, by decide, h.run (.halt rfl)⟩
  | cons k ks ih =>
    let L := (keysWord ks).length
    let A := (field k).length
    have hA : A = 2*k.length+1 := by
      unfold A
      induction k with
      | nil => rfl
      | cons x k ih => simp [field,ih]; omega
    have hin : keysWord (k::ks) = field k++keysWord ks := rfl
    have hlen : (keysWord (k::ks)).length = A+L := by rw [hin,List.length_append]
    obtain ⟨a,ha,hr⟩ := scan ks 0 k []
    simp only [List.append_nil] at hr
    have first := (load k (keysWord ks) []).trans hr
    simp only [List.length_nil,Nat.add_zero] at first
    rw [← hin] at first
    let count := capped 0 (ks.count k)
    by_cases no : ks.count k < 2
    · have hn : count.val ≠ 2 := by
        dsimp [count,capped]
        omega
      have action : StackSteps machine (frame (tag count true) [] [] k [] (keysWord ks).reverse) 1
          (frame 3 [] [] k [] (keysWord ks).reverse) := by
        apply step (a := .keep) (b := .keep) (c := .keep) (d := .keep) (e := .keep)
        generalize eq : count = c at hn ⊢
        fin_cases c <;> first | rfl | contradiction
      obtain ⟨b,hb,hs⟩ := ih
      change b ≤ 12*L^2+2 at hb
      have mid := action.trans (clearQuery k (keysWord ks).reverse)
      simp only [List.reverse_reverse,List.length_reverse] at mid
      have run := (first.trans mid).run hs
      refine ⟨3*k.length+2+a+(1+(k.length+L+2))+b, ?_, ?_⟩
      · change a ≤ 3*L at ha
        rw [hlen]
        have hl : L ≤ A*L := by simpa using Nat.mul_le_mul_right L (show 1 ≤ A by omega)
        have hh : A ≤ A^2 := by
          rw [pow_two]
          simpa using Nat.mul_le_mul_left A (show 1 ≤ A by omega)
        rw [show (A+L)^2 = A^2+2*(A*L)+L^2 by ring]
        omega
      · simpa [accept,no] using run
    · have hn : count.val = 2 := by
        dsimp [count,capped]
        omega
      have action : StackSteps machine (frame (tag count true) [] [] k [] (keysWord ks).reverse) 1
          (frame 21 [] [false] k [] (keysWord ks).reverse) := by
        apply step (a := .keep) (b := .push false) (c := .keep) (d := .keep) (e := .keep)
        generalize eq : count = c at hn ⊢
        fin_cases c <;> first | rfl | contradiction
      have run := (first.trans action).run (.halt rfl)
      refine ⟨3*k.length+2+a+1+1, ?_, ?_⟩
      · change a ≤ 3*L at ha
        rw [hlen]
        have hl : L ≤ A*L := by simpa using Nat.mul_le_mul_right L (show 1 ≤ A by omega)
        have hh : A ≤ A^2 := by
          rw [pow_two]
          simpa using Nat.mul_le_mul_left A (show 1 ≤ A by omega)
        rw [show (A+L)^2 = A^2+2*(A*L)+L^2 by ring]
        omega
      · simpa [accept,no] using run

def program : Program := .primitive machine

theorem program_runs (keys : List Word) :
    ∃ bit : Bool, (bit = true ↔ ∀ q, keys.count q ≤ 2) ∧
      ∃ t ≤ 12*(keysWord keys).length^2+2, program.Runs (keysWord keys) t [bit] := by
  have hi : machine.initial (keysWord keys) = frame 0 (keysWord keys) [] [] [] [] := by
    apply congrArg (fun st : Fin 5 → Word => (⟨(0 : Fin 22),st⟩ : Frame machine))
    funext j
    fin_cases j <;> rfl
  obtain ⟨t,ht,hr⟩ := run_loop keys
  exact ⟨accept keys,accept_iff keys,t,ht,.primitive (hi.symm ▸ hr)⟩

#print axioms program_runs

end WidthPaper.ReadTwo.StackOccurrences
