import ReadTwoEvent

namespace WidthPaper.ReadTwo

/-- Remove the first matching item while retaining the order of the rest. -/
def pluck {A : Type} (p : A → Bool) : List A → Option (A × List A)
  | [] => none
  | a :: as =>
    if p a then some (a,as)
    else (pluck p as).map fun (b,bs) => (b,a :: bs)

theorem pluck_some {A : Type} {p : A → Bool} {xs : List A} {a : A} {ys : List A}
    (h : pluck p xs = some (a,ys)) : p a = true ∧ xs.Perm (a :: ys) := by
  induction xs generalizing ys with
  | nil => simp [pluck] at h
  | cons b bs ih =>
    by_cases hb : p b = true
    · simp only [pluck, hb, if_true, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl,rfl⟩ := h
      exact ⟨hb,List.Perm.refl _⟩
    · cases e : pluck p bs with
      | none => simp [pluck, hb, e] at h
      | some v =>
        obtain ⟨c,cs⟩ := v
        simp [pluck, hb, e] at h
        obtain ⟨rfl,rfl⟩ := h
        obtain ⟨ha,hp⟩ := ih e
        exact ⟨ha,(hp.cons b).trans (List.Perm.swap _ _ _)⟩

theorem pluck_none {A : Type} {p : A → Bool} {xs : List A} :
    pluck p xs = none ↔ ∀ a ∈ xs, p a = false := by
  induction xs with
  | nil => simp [pluck]
  | cons a as ih =>
    cases hp : p a <;> cases e : pluck p as <;>
      simp_all [pluck]

def containsVar {n : Nat} (v : Fin n) (c : Clause n) : Bool :=
  c.any (fun l => l.index == v)

theorem containsVar_spec {n : Nat} {v : Fin n} {c : Clause n} :
    containsVar v c = true ↔ ∃ l ∈ c, l.index = v := by
  simp [containsVar, List.any_eq_true]

inductive Cursor (n : Nat)
  | idle
  | anchor (a : Fin n)
  | tip (a v : Fin n) (side : Bool)

def sideSlot (side : Bool) : Fin 3 := if side then 2 else 1

def Cursor.loc {n : Nat} : Cursor n → Slots (Fin n)
  | .idle => fun _ => none
  | .anchor a => fun v => if v = a then some 0 else none
  | .tip a v side => fun u => if u = a then some 0 else if u = v then some (sideSlot side) else none

def Cursor.rank {n : Nat} : Cursor n → Nat
  | .idle => 0
  | .anchor _ => 1
  | .tip _ _ _ => 2

def newVariable {n : Nat} (q : Cursor n) (c : Clause n) : Option (Fin n) :=
  (c.find? fun l => (q.loc l.index).isNone).map Literal.index

/-- Host a clause meeting the anchor, introducing at most one new vertex. -/
def anchorClause {n : Nat} (a : Fin n) (c : Clause n) :
    List (RawEvent n) × Cursor n :=
  match newVariable (.anchor a) c with
  | none => ([.clause c], .anchor a)
  | some u => ([.introduce u (sideSlot false), .clause c], .tip a u false)

/-- Host a clause meeting the current tip and retire it. The anchor remains
live, so an edge that closes the cycle is handled in the same scan. -/
def tipClause {n : Nat} (a v : Fin n) (side : Bool) (c : Clause n) :
    List (RawEvent n) × Cursor n :=
  match newVariable (.tip a v side) c with
  | none => ([.clause c,.forget v (sideSlot side)], .anchor a)
  | some u =>
    ([.introduce u (sideSlot (!side)), .clause c, .forget v (sideSlot side)], .tip a u (!side))

def sweepStep {n : Nat} (q : Cursor n) (pending : List (Clause n)) :
    Option (List (RawEvent n) × Cursor n × List (Clause n)) :=
  match q, pending with
  | .idle, [] => none
  | .idle, ([] : Clause n) :: cs => some ([.clause []], .idle, cs)
  | .idle, (l :: ls) :: cs =>
    let (events, next) := anchorClause l.index (l :: ls)
    some (.introduce l.index 0 :: events, next, cs)
  | .anchor a, cs =>
    match pluck (containsVar a) cs with
    | none => some ([.forget a 0], .idle, cs)
    | some (c,rest) =>
      let (events,next) := anchorClause a c
      some (events,next,rest)
  | .tip a v side, cs =>
    match pluck (containsVar v) cs with
    | none => some ([.forget v (sideSlot side)], .anchor a, cs)
    | some (c,rest) =>
      let (events,next) := tipClause a v side c
      some (events,next,rest)

def sweep {n : Nat} : Nat → Cursor n → List (Clause n) → List (RawEvent n)
  | 0, _, _ => []
  | fuel+1, q, pending =>
    match sweepStep q pending with
    | none => []
    | some (es,q',rest) => es ++ sweep fuel q' rest

def rawEvents (x : Raw2CNF) : List (RawEvent x.n) :=
  sweep (3*x.clauses.length+1) .idle x.clauses

theorem sweepStep_length {n : Nat} {q q' : Cursor n} {cs rest : List (Clause n)}
    {es : List (RawEvent n)} (h : sweepStep q cs = some (es,q',rest)) :
    es.length ≤ 3 := by
  cases q with
  | idle =>
    cases cs with
    | nil => simp [sweepStep] at h
    | cons c cs =>
      cases c with
      | nil =>
        simp [sweepStep] at h
        rcases h with ⟨rfl,_,_⟩
        simp
      | cons l ls =>
        cases e : newVariable (.anchor l.index) (l :: ls) <;>
          simp [sweepStep, anchorClause, e] at h <;> rcases h with ⟨rfl,_,_⟩ <;> simp
  | anchor a =>
    cases e : pluck (containsVar a) cs with
    | none =>
      simp [sweepStep,e] at h
      rcases h with ⟨rfl,_,_⟩
      simp
    | some pair =>
      obtain ⟨c,rs⟩ := pair
      cases f : newVariable (.anchor a) c <;>
        simp [sweepStep,e,anchorClause,f] at h <;> rcases h with ⟨rfl,_,_⟩ <;> simp
  | tip a v b =>
    cases e : pluck (containsVar v) cs with
    | none =>
      simp [sweepStep,e] at h
      rcases h with ⟨rfl,_,_⟩
      simp
    | some pair =>
      obtain ⟨c,rs⟩ := pair
      cases f : newVariable (.tip a v b) c <;>
        simp [sweepStep,e,tipClause,f] at h <;> rcases h with ⟨rfl,_,_⟩ <;> simp

theorem sweep_length {n : Nat} (fuel : Nat) (q : Cursor n) (cs : List (Clause n)) :
    (sweep fuel q cs).length ≤ 3*fuel := by
  induction fuel generalizing q cs with
  | zero => simp [sweep]
  | succ fuel ih =>
    cases h : sweepStep q cs with
    | none => simp [sweep,h]
    | some v =>
      obtain ⟨es,q',rest⟩ := v
      rw [sweep, h, List.length_append]
      have h₁ := sweepStep_length h
      have h₂ := ih q' rest
      omega

theorem rawEvents_length (x : Raw2CNF) :
    (rawEvents x).length ≤ 9*x.clauses.length+3 := by
  unfold rawEvents
  have h := sweep_length (3*x.clauses.length+1) (.idle : Cursor x.n) x.clauses
  omega

#print axioms pluck_some
#print axioms pluck_none
#print axioms rawEvents_length

end WidthPaper.ReadTwo

