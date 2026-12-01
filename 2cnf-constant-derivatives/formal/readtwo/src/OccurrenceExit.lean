import OccurrenceBank
namespace WidthPaper.ReadTwo.Complete.OccurrenceBank.Scratch
open StackLookup
set_option autoImplicit false
set_option maxHeartbeats 2500000

-- Replay local scan lemmas against the frozen OccurrenceBank.machine.
-- They are private in the baseline. No machine action or frame is redefined.
private def tag (k : Count) (same : Bool) : Fin 22 :=
  ⟨6+2*k.val+same.toNat, by have := k.isLt; cases same <;> simp <;> omega⟩

private def digit (k : Count) (same : Bool) : Fin 22 :=
  ⟨12+2*k.val+same.toNat, by have := k.isLt; cases same <;> simp <;> omega⟩

private def restore (k : Count) : Fin 22 := ⟨18+k.val, by have := k.isLt; omega⟩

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

private theorem loadReverse (keys : Word) (rev query out : Word) :
    StackSteps machine (frame 2 keys out query rev []) (rev.length+1)
      (frame (tag 0 true) keys out (rev.reverse++query) [] []) := by
  induction rev generalizing query with
  | nil =>
    exact step (a := .keep) (b := .keep) (c := .keep) (d := .keep) (e := .keep) rfl
  | cons b bs ih =>
    have h := step (s := 2) (s' := 2) (i := keys) (o := out) (q := query)
      (p := b::bs) (r := []) (a := .keep) (b := .keep) (c := .push b) (d := .pop) (e := .keep) rfl
    simpa [List.reverse_cons,List.append_assoc,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using h.trans (ih (b::query))

private theorem load (key tail rev out : Word) :
    StackSteps machine (frame 0 (field key++tail) out [] rev []) (3*key.length+2+rev.length)
      (frame (tag 0 true) tail out (rev.reverse++key) [] []) := by
  induction key generalizing rev with
  | nil =>
    have h := step (s := 0) (s' := 2) (i := false::tail) (o := out) (q := [])
      (p := rev) (r := []) (a := .pop) (b := .keep) (c := .keep) (d := .keep) (e := .keep) rfl
    have rr := h.trans (loadReverse tail rev [] out)
    simpa [field,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using rr
  | cons b bs ih =>
    have h := step (s := 0) (s' := 1) (i := true::b::(field bs++tail)) (o := out) (q := [])
      (p := rev) (r := []) (a := .pop) (b := .keep) (c := .keep) (d := .keep) (e := .keep) rfl
    have h' := step (s := 1) (s' := 0) (i := b::(field bs++tail)) (o := out) (q := [])
      (p := rev) (r := []) (a := .pop) (b := .keep) (c := .keep) (d := .push b) (e := .keep) rfl
    have rr := h.trans (h'.trans (ih (b::rev)))
    have cost : 1+(1+(3*bs.length+2+(b::rev).length)) = 3*(b::bs).length+2+rev.length := by simp; omega
    rw [cost] at rr
    simpa [field,List.reverse_cons,List.append_assoc] using rr

private theorem restoreQuery (k : Count) (tail q pref rev out : Word) :
    StackSteps machine (frame (restore k) tail out q pref rev) (pref.length+1)
      (frame (tag k true) tail out (pref.reverse++q) [] rev) := by
  induction pref generalizing q with
  | nil =>
    apply step (a := .keep) (b := .keep) (c := .keep) (d := .keep) (e := .keep)
    fin_cases k <;> rfl
  | cons b bs ih =>
    have h : StackSteps machine (frame (restore k) tail out q (b::bs) rev) 1
        (frame (restore k) tail out (b::q) bs rev) := by
      apply step (a := .keep) (b := .keep) (c := .push b) (d := .pop) (e := .keep)
      fin_cases k <;> rfl
    simpa [List.reverse_cons,List.append_assoc,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using h.trans (ih (b::q))

private theorem compareKey (k : Count) (same : Bool) (key q tail pref rev out : Word) :
    ∃ t ≤ 3*key.length+pref.length+2,
    StackSteps machine (frame (tag k same) (field key++tail) out q pref rev) t
      (frame (tag (bump k (same && (key == q))) true) tail out (pref.reverse++q) [] ((field key).reverse++rev)) := by
  induction key generalizing same q pref rev with
  | nil =>
    have h : StackSteps machine (frame (tag k same) (false::tail) out q pref rev) 1
        (frame (restore (bump k (same && q.isEmpty))) tail out q pref (false::rev)) := by
      apply step (a := .pop) (b := .keep) (c := .keep) (d := .keep) (e := .push false)
      fin_cases k <;> cases same <;> cases q <;> rfl
    refine ⟨1+(pref.length+1),by simp; omega,?_⟩
    simpa [field,List.isEmpty_iff] using h.trans (restoreQuery (bump k (same && q.isEmpty)) tail q pref (false::rev) out)
  | cons b bs ih =>
    let suffix := field bs++tail
    have h : StackSteps machine (frame (tag k same) (true::b::suffix) out q pref rev) 1
        (frame (digit k same) (b::suffix) out q pref (true::rev)) := by
      apply step (a := .pop) (b := .keep) (c := .keep) (d := .keep) (e := .push true)
      fin_cases k <;> cases same <;> rfl
    cases q with
    | nil =>
      have h' : StackSteps machine (frame (digit k same) (b::suffix) out [] pref (true::rev)) 1
          (frame (tag k false) suffix out [] pref (b::true::rev)) := by
        apply step (a := .pop) (b := .keep) (c := .keep) (d := .keep) (e := .push b)
        fin_cases k <;> cases same <;> rfl
      obtain ⟨t,ht,hr⟩ := ih false [] pref (b::true::rev)
      refine ⟨1+(1+t),by simp only [List.length_cons]; omega,?_⟩
      simpa [field,suffix,List.reverse_cons,List.append_assoc] using h.trans (h'.trans hr)
    | cons c cs =>
      have h' : StackSteps machine (frame (digit k same) (b::suffix) out (c::cs) pref (true::rev)) 1
          (frame (tag k (same && (b == c))) suffix out cs (c::pref) (b::true::rev)) := by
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

private theorem scan (keys : List Word) (k : Count) (q rev out : Word) :
    ∃ t ≤ 3*(keysWord keys).length,
      StackSteps machine (frame (tag k true) (keysWord keys) out q [] rev) t
        (frame (tag (capped k (keys.count q)) true) [] out q [] ((keysWord keys).reverse++rev)) := by
  induction keys generalizing k rev with
  | nil =>
    have hk : capped k 0 = k := Fin.ext (by simp [capped]; omega)
    simp [keysWord,hk]
    exact .nil _
  | cons key keys ih =>
    obtain ⟨a,ha,hr⟩ := compareKey k true key q (keysWord keys) [] rev out
    obtain ⟨b,hb,hs⟩ := ih (bump k (key == q)) ((field key).reverse++rev)
    simp only [Bool.true_and,List.reverse_nil,List.nil_append] at hr
    have hs' := hr.trans hs
    rw [capped_cons] at hs'
    refine ⟨a+b, ?_, ?_⟩
    · have len : ∀ k : Word, (field k).length = 2*k.length+1 := by
        intro k
        induction k with
        | nil => rfl
        | cons x k ih => simp [field]; omega
      simp only [keysWord,List.flatMap_cons,List.length_append,len]
      simp only [List.length_nil,Nat.add_zero] at ha
      change b ≤ 3*(keys.flatMap field).length at hb
      omega
    · simpa [keysWord,List.reverse_append,List.append_assoc] using hs'

private theorem rewindInput (acc input out : Word) :
    StackSteps machine (frame 4 input out [] [] acc) (acc.length+1)
      (frame 0 (acc.reverse++input) out [] [] []) := by
  induction acc generalizing input with
  | nil => exact step (a := .keep) (b := .keep) (c := .keep) (d := .keep) (e := .keep) rfl
  | cons b bs ih =>
    have h := step (s := 4) (s' := 4) (i := input) (o := out) (q := []) (p := []) (r := b::bs)
      (a := .push b) (b := .keep) (c := .keep) (d := .keep) (e := .pop) rfl
    simpa [List.reverse_cons,List.append_assoc,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using h.trans (ih (b::input))

private theorem clearQuery (q acc out : Word) :
    StackSteps machine (frame 3 [] out q [] acc) (q.length+acc.length+2)
      (frame 0 acc.reverse out [] [] []) := by
  induction q with
  | nil =>
    have h := step (s := 3) (s' := 4) (i := []) (o := out) (q := []) (p := []) (r := acc)
      (a := .keep) (b := .keep) (c := .keep) (d := .keep) (e := .keep) rfl
    simpa [Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using h.trans (rewindInput acc [] out)
  | cons b bs ih =>
    have h := step (s := 3) (s' := 3) (i := []) (o := out) (q := b::bs) (p := []) (r := acc)
      (a := .keep) (b := .keep) (c := .pop) (d := .keep) (e := .keep) rfl
    simpa [Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using h.trans ih

theorem clean_success (keys : List Word) (out : Word) (two : ∀ j, keys.count j ≤ 2) :
    ∃ t ≤ 12*(keysWord keys).length^2+2,
      StackSteps machine (frame 0 (keysWord keys) out [] [] []) t
        (frame 21 [] (scanOutput keys out) [] [] []) := by
  induction keys generalizing out with
  | nil =>
    exact ⟨1,by decide,step (a := .keep) (b := .push true) (c := .keep) (d := .keep) (e := .keep) rfl⟩
  | cons k ks ih =>
    let L := (keysWord ks).length
    let A := (field k).length
    have hA : A = 2*k.length+1 := by
      unfold A
      induction k with
      | nil => rfl
      | cons x k ih => simp [field]; omega
    have hin : keysWord (k::ks) = field k++keysWord ks := rfl
    have hlen : (keysWord (k::ks)).length = A+L := by rw [hin,List.length_append]
    obtain ⟨a,ha,hr⟩ := scan ks 0 k [] out
    simp only [List.append_nil] at hr
    have first := (load k (keysWord ks) [] out).trans hr
    simp only [List.length_nil,Nat.add_zero] at first
    rw [← hin] at first
    let count := capped 0 (ks.count k)
    have small (j : Word) : ks.count j ≤ 2 := by
      have h := two j
      simp only [List.count_cons] at h
      split at h <;> omega
    have no : ks.count k < 2 := by have h := two k; simp at h; omega
    have hn : count.val ≠ 2 := by
      dsimp [count,capped]
      omega
    let op := if ks.count k = 0 then StackOp.push true else .keep
    let nextOut := op.apply out
    have hz : count.val = 0 ↔ ks.count k = 0 := by
      dsimp [count,capped]
      omega
    have action : StackSteps machine (frame (tag count true) [] out k [] (keysWord ks).reverse) 1
        (frame 3 [] nextOut k [] (keysWord ks).reverse) := by
      apply step (a := .keep) (b := op) (c := .keep) (d := .keep) (e := .keep)
      simp only [op,← hz]
      generalize eq : count = c at hn ⊢
      fin_cases c <;> first | rfl | contradiction
    obtain ⟨b,hb,hs⟩ := ih nextOut small
    change b ≤ 12*L^2+2 at hb
    have mid := action.trans (clearQuery k (keysWord ks).reverse nextOut)
    simp only [List.reverse_reverse,List.length_reverse] at mid
    have run := (first.trans mid).trans hs
    refine ⟨3*k.length+2+a+(1+(k.length+L+2))+b, ?_, ?_⟩
    · change a ≤ 3*L at ha
      rw [hlen]
      have hl : L ≤ A*L := by simpa using Nat.mul_le_mul_right L (show 1 ≤ A by omega)
      have hh : A ≤ A^2 := by
        rw [pow_two]
        simpa using Nat.mul_le_mul_left A (show 1 ≤ A by omega)
      rw [show (A+L)^2 = A^2+2*(A*L)+L^2 by ring]
      omega
    · by_cases hz : ks.count k = 0 <;> simpa [scanOutput,no,hz,nextOut,op,StackOp.apply] using run

private theorem same_output {m : Machine} {f : Frame m} {t : Nat} {w : Word}
    (a : m.Runs f t w) {t' : Nat} {w' : Word} (b : m.Runs f t' w') : w = w' := by
  induction a generalizing t' w' with
  | halt h =>
    cases b with
    | halt => rfl
    | next h' _ => rw [h] at h'; contradiction
  | next h _ ih =>
    cases b with
    | halt h' => rw [h'] at h; contradiction
    | next h' later =>
      rw [h] at h'
      cases h'
      exact ih later

theorem accept_frame (keys : List Word) (two : ∀ j, keys.count j ≤ 2) :
    ∃ t ≤ 12*(keysWord keys).length^2+2, StackSteps machine (machine.initial (keysWord keys)) t
      (frame 21 [] (true::List.replicate (lastCount keys) true) [] [] []) := by
  obtain ⟨t,ht,path⟩ := clean_success keys [] two
  have initial : machine.initial (keysWord keys) = frame 0 (keysWord keys) [] [] [] [] := by
    apply congrArg (fun st : Fin 5 → Word => (⟨(0 : Fin 22),st⟩ : Frame machine))
    funext j
    fin_cases j <;> rfl
  rw [← initial] at path
  obtain ⟨_,_,_,run,_,count⟩ := physical_read_two_and_distinct keys
  cases run with
  | primitive a =>
    have halt : machine.Runs (frame 21 [] (scanOutput keys []) [] [] []) 1 (scanOutput keys []) :=
      .halt rfl
    have eq := (same_output (path.run halt) a).trans (count two)
    rw [eq] at path
    exact ⟨_,ht,path⟩

#print axioms clean_success
#print axioms accept_frame
end WidthPaper.ReadTwo.Complete.OccurrenceBank.Scratch
