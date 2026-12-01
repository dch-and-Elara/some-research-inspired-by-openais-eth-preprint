import ReadTwoGenerated
import ReadTwoPrice

namespace WidthPaper.ReadTwo

def pluckScans {A : Type} (p : A → Bool) : List A → Nat
  | [] => 0
  | a :: as => if p a then 1 else 1 + pluckScans p as

theorem pluckScans_le {A : Type} (p : A → Bool) (as : List A) :
    pluckScans p as ≤ as.length := by
  induction as with
  | nil => rfl
  | cons a as ih =>
    by_cases h : p a = true
    · simp [pluckScans,h]
    · simp [pluckScans,h]
      omega

def scanStep {n : Nat} (q : Cursor n) (cs : List (Clause n)) : Nat :=
  match q with
  | .idle => 1
  | .anchor a => 1 + pluckScans (containsVar a) cs
  | .tip _ v _ => 1 + pluckScans (containsVar v) cs

theorem scanStep_le {n : Nat} (q : Cursor n) (cs : List (Clause n)) :
    scanStep q cs ≤ cs.length+1 := by
  cases q with
  | idle => simp [scanStep]
  | anchor a =>
    change 1 + pluckScans (containsVar a) cs ≤ cs.length+1
    have h := pluckScans_le (containsVar a) cs
    omega
  | tip a v b =>
    change 1 + pluckScans (containsVar v) cs ≤ cs.length+1
    have h := pluckScans_le (containsVar v) cs
    omega

/-- Charge one control test and each visited clause in the executed traversal. -/
def sweepScans {n : Nat} : Nat → Cursor n → List (Clause n) → Nat
  | 0, _, _ => 0
  | fuel+1, q, cs => scanStep q cs +
    match sweepStep q cs with
    | none => 0
    | some (_,q',rest) => sweepScans fuel q' rest

theorem sweepStep_pending_le {n : Nat} {q q' : Cursor n} {cs rest : List (Clause n)}
    {es : List (RawEvent n)} (h : sweepStep q cs = some (es,q',rest)) :
    rest.length ≤ cs.length := by
  have hd := sweepStep_decreases h
  have hr : q.rank ≤ 2 := by cases q <;> simp [Cursor.rank]
  unfold measure at hd
  omega

theorem sweepScans_le {n : Nat} (fuel : Nat) (q : Cursor n) (cs : List (Clause n)) :
    sweepScans fuel q cs ≤ fuel*(cs.length+1) := by
  induction fuel generalizing q cs with
  | zero => simp [sweepScans]
  | succ fuel ih =>
    cases e : sweepStep q cs with
    | none =>
      simp only [sweepScans, e, Nat.add_zero]
      exact (scanStep_le q cs).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
    | some v =>
      obtain ⟨es,q',rest⟩ := v
      have hread := scanStep_le q cs
      have htail := (ih q' rest).trans (Nat.mul_le_mul_left fuel
        (Nat.add_le_add_right (sweepStep_pending_le e) 1))
      simp only [sweepScans,e,Nat.succ_mul]
      omega

theorem rawClauseWord_length (x : Raw2CNF) : x.clauses.length ≤ x.word.length := by
  have hn (n : Nat) : 1 ≤ (natWord n).length := by
    simp only [natWord,List.length_append,List.length_replicate,List.length_singleton]
    omega
  have hl (cs : List (Clause x.n)) :
      cs.length ≤ (cs.flatMap (listWord literalWord)).length := by
    induction cs with
    | nil => rfl
    | cons c cs ih =>
      simp only [List.length_cons,List.flatMap_cons,List.length_append, listWord]
      have h := hn c.length
      omega
  have h := hl x.clauses
  simp only [Raw2CNF.word,listWord,List.length_append]
  omega

theorem rawTraversal_scans_bound (x : Raw2CNF) :
    sweepScans (3*x.clauses.length+1) .idle x.clauses ≤
      (3*x.word.length+1)*(x.word.length+1) := by
  have h := rawClauseWord_length x
  apply (sweepScans_le (3*x.clauses.length+1) .idle x.clauses).trans
  exact Nat.mul_le_mul (by omega) (by omega)

theorem encodeEvents_length {n : Nat} (loc : Slots (Fin n)) (es : List (RawEvent n)) :
    (encodeEvents loc es).length = es.length := by
  induction es generalizing loc with
  | nil => rfl
  | cons e es ih => simp [encodeEvents,ih]

theorem rawEncodedEvents_length (x : Raw2CNF) :
    (encodeEvents (Context.empty x.n).loc (rawEvents x)).length ≤ 9*x.word.length+3 := by
  rw [encodeEvents_length]
  have h := rawEvents_length x
  have hw := rawClauseWord_length x
  omega

/-- Instantiate the earlier physical counter-call budget on the generated
path and the actual raw word length. -/
theorem rawPriceCalls_bound (x : Raw2CNF) :
    let es := encodeEvents (Context.empty x.n).loc (rawEvents x)
    let bound := 9*x.word.length+3
    countCandidates es * (9*(es.length+1)+11) ≤ 2*(2^(2^8)*2)* (bound*(9*bound+20)) := by
  dsimp only
  apply (price_call_budget _).trans
  have hl := rawEncodedEvents_length x
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul hl (by omega))

#print axioms rawTraversal_scans_bound
#print axioms rawEncodedEvents_length
#print axioms rawPriceCalls_bound

end WidthPaper.ReadTwo

