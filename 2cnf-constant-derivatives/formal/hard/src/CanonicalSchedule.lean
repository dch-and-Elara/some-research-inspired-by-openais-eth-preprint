import CanonicalSource
import PhysicalOrder

namespace WidthPaper.Emitter

open CNFCompiler

abbrev RawLiteral := Nat × Bool
abbrev RawCNF := List (List RawLiteral)

def rawLiteral (l : Literal n) : RawLiteral := (l.index.val,l.sign)

/-- Exposes the ordered canonical clauses used by the actual entry. Both
the literal order and the lexicographic clause order come from SourceInput. -/
def denseCNF (s : SAT3) : Nat × RawCNF :=
  let p := canonicalDense s
  (p.n,(CNFTrace.normalized p).map (List.map rawLiteral))

/-- Build the entire little-endian address table, including the repeated
last row when the canonical clause count is not a power of two. -/
def cachedRows (p : SAT3) (h : 0 < (CNFTrace.normalized p).length) :
    Vector (Finset (Fin p.n × Bool)) (2^CNFTrace.addressWidth p) :=
  let cs := (CNFTrace.normalized p).toArray.map
    (fun c => (c.map fun l => (l.index,l.sign)).toFinset)
  Vector.ofFn (fun j => cs[min j.val (cs.size-1)]'(by
    have hs : 0 < cs.size := by simpa [cs] using h
    omega))

@[simp] theorem cachedRows_at (p : SAT3) (h : 0 < (CNFTrace.normalized p).length)
    (j : Fin (2^CNFTrace.addressWidth p)) :
    (cachedRows p h).get j = CNFTrace.rowClause p h j := by
  change (cachedRows p h)[j.val] = _
  simp [cachedRows,CNFTrace.rowClause,CNFTrace.rowIndex,List.get_eq_getElem]

theorem cachedRows_suffix (p : SAT3) (h : 0 < (CNFTrace.normalized p).length)
    (j : Fin (2^CNFTrace.addressWidth p)) (hj : (CNFTrace.normalized p).length ≤ j.val) :
    (cachedRows p h).get j =
      (((CNFTrace.normalized p).getLast (List.ne_nil_of_length_pos h)).map
        (fun l => (l.index,l.sign))).toFinset := by
  rw [cachedRows_at]
  unfold CNFTrace.rowClause
  have hmin : min j.val ((CNFTrace.normalized p).length-1) =
      (CNFTrace.normalized p).length-1 := Nat.min_eq_right (by omega)
  simp [CNFTrace.rowIndex, hmin, List.getLast_eq_getElem, List.get_eq_getElem]

structure ScheduledNet where
  inputs : Nat
  gates : Array (Gate Nat)
  output : Nat

def registerNumber (publicRank : I → Nat) (inputs : Nat) : CNFTrace.Register I → Nat
  | .inl i => publicRank i
  | .inr j => inputs+j

def numberGate (f : I → Nat) : Gate I → Gate Nat
  | .const b => .const b
  | .not a => .not (f a)
  | .and a b => .and (f a) (f b)
  | .xor a b => .xor (f a) (f b)

@[simp] theorem numberGate_eval (f : I → Nat) (g : Gate I) (a : Nat → Bool) :
    (numberGate f g).eval a = g.eval (a ∘ f) := by
  cases g <;> rfl

def numberSchedule (publicRank : I → Nat) (inputs : Nat)
    (result : CNFTrace.Register I × CNFTrace.Table I) : ScheduledNet :=
  let f := registerNumber publicRank inputs
  ⟨inputs,(result.2.map (numberGate f)).toArray,f result.1⟩

/-- The real emitter runs the very same gate schedule for each target.
The cached table and numerical register representation are executable. -/
def scheduledNet (p : SAT3) (zero : Bool) (h : 0 < (CNFTrace.normalized p).length) :
    ScheduledNet :=
  let k := CNFTrace.addressWidth p
  let rows := cachedRows p h
  if zero then
    numberSchedule CNFTrace.publicRankZero (2*p.n+k+1)
      ((CNFTrace.programZero (CNFTrace.zeroPins p.n k) (.inr ()) rows.get).run [])
  else
    numberSchedule CNFTrace.publicRankOne (2*p.n+k)
      ((CNFTrace.programOne (CNFTrace.onePins p.n k) rows.get).run [])

theorem scheduledNet_one (p : SAT3) (h : 0 < (CNFTrace.normalized p).length) :
    scheduledNet p false h =
      numberSchedule CNFTrace.publicRankOne (2*p.n+CNFTrace.addressWidth p)
        (CNFTrace.emittedOne p h) := by
  have hr : (cachedRows p h).get = CNFTrace.rowClause p h := funext (cachedRows_at p h)
  simp [scheduledNet,CNFTrace.emittedOne,hr]

theorem scheduledNet_zero (p : SAT3) (h : 0 < (CNFTrace.normalized p).length) :
    scheduledNet p true h =
      numberSchedule CNFTrace.publicRankZero (2*p.n+CNFTrace.addressWidth p+1)
        (CNFTrace.emittedZero p h) := by
  have hr : (cachedRows p h).get = CNFTrace.rowClause p h := funext (cachedRows_at p h)
  simp [scheduledNet,CNFTrace.emittedZero,hr]

theorem normalized_length_le (p : SAT3) :
    (CNFTrace.normalized p).length ≤ p.clauses.length := by
  unfold CNFTrace.normalized
  rw [List.length_mergeSort]
  refine (List.dedup_sublist _).length_le.trans ?_
  simpa only [List.length_map] using
    List.length_filter_le (fun c => !CNFTrace.tautological c) (p.clauses.map CNFTrace.normalizeClause)

/-- The padded allocation itself is bounded by the original source size,
including for a large binary declaration of unused variables. -/
theorem paddedAddress_count_bits (s : SAT3) (h : 0 < (CNFTrace.normalized (canonicalDense s)).length) :
    2^CNFTrace.addressWidth (canonicalDense s) ≤ 2*s.word.length := by
  let p := canonicalDense s
  have hc : (CNFTrace.normalized p).length ≤ s.word.length :=
    (normalized_length_le p).trans (by
      rw [canonicalDense_clause_count s]
      exact source_clause_count_bits s)
  change 2^CNFTrace.addressWidth p ≤ _
  cases hw : CNFTrace.addressWidth p with
  | zero =>
    rw [Nat.pow_zero]
    exact Nat.le_trans (Nat.succ_le_of_lt (h.trans_le hc)) (by omega)
  | succ k =>
    have hk : k < Nat.clog 2 (CNFTrace.normalized p).length := by
      change k < CNFTrace.addressWidth p
      omega
    have hl := (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mp hk
    rw [Nat.pow_succ]
    omega

end WidthPaper.Emitter
