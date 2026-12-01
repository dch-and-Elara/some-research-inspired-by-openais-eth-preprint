import ReadTwoDP
import AOracleMachineTime

namespace WidthPaper.ReadTwo.Counter

open AOracleMachineTime

/-- Stored counter bits are little-endian. Each record contains the bit
of the left counter, then the bit of the right counter. -/
def records (xs : List (Bool × Bool)) : Word :=
  xs.flatMap fun (a,b) => [a,b]

def update (old a b : Bool) : Bool := if a == b then old else b

def scan (old : Bool) : List (Bool × Bool) → Bool
  | [] => old
  | (a,b)::xs => scan (update old a b) xs

theorem scan_order (xs : List (Bool × Bool)) (old : Bool) :
    scan old xs = ((orderCore xs).result.1 || ((orderCore xs).result.2 && old)) := by
  induction xs generalizing old with
  | nil => cases old <;> rfl
  | cons pair xs ih =>
    obtain ⟨a,b⟩ := pair
    rw [scan, ih]
    cases ht : (orderCore xs).result with
    | mk lt eq =>
      cases lt <;> cases eq <;> cases a <;> cases b <;> cases old <;>
        simp [orderCore, ht, update]

private def ready (old : Bool) : Fin 7 := if old then 1 else 0
private def waiting (old a : Bool) : Fin 7 :=
  if a then (if old then 5 else 4) else (if old then 3 else 2)
private def popInput (i : Fin 2) : StackOp := if i.val = 0 then .pop else .keep
private def putAnswer (b : Bool) (i : Fin 2) : StackOp :=
  if i.val = 1 then .push b else .keep

def machine : Machine where
  work := 0
  states := 7
  start := 0
  action q top :=
    if q.val = 6 then none
    else if q.val < 2 then
      let old := q.val == 1
      match top 0 with
      | none => some (6, putAnswer old)
      | some a => some (waiting old a, popInput)
    else
      match top 0 with
      | none => none
      | some b => some (ready (update ((q.val == 3) || (q.val == 5)) (q.val ≥ 4) b), popInput)

private def reg (input output : Word) (i : Fin 2) : Word :=
  if i.val = 0 then input else output

private theorem popped (a : Bool) (w : Word) :
    (fun i => (popInput i).apply (reg (a::w) [] i)) = reg w [] := by
  funext i
  by_cases h : i.val = 0 <;> simp [popInput,reg,h,StackOp.apply]

private theorem pushed (b : Bool) :
    (fun i => (putAnswer b i).apply (reg [] [] i)) = reg [] [b] := by
  funext i
  fin_cases i <;> rfl

theorem scan_run (xs : List (Bool × Bool)) (old : Bool) :
    machine.Runs ⟨ready old, reg (records xs) []⟩ (2*xs.length+2) [scan old xs] := by
  induction xs generalizing old with
  | nil =>
    apply Machine.Runs.next (q := (6 : Fin 7)) (op := putAnswer old)
    · cases old <;> rfl
    · change machine.Runs ⟨(6 : Fin 7),fun i => (putAnswer old i).apply (reg [] [] i)⟩ 1 [old]
      erw [pushed old]
      exact Machine.Runs.halt (by rfl)
  | cons pair xs ih =>
    obtain ⟨a,b⟩ := pair
    rw [List.length_cons, show 2*(xs.length+1)+2 = (2*xs.length+2)+1+1 by omega]
    apply Machine.Runs.next (q := waiting old a) (op := popInput)
    · cases old <;> cases a <;> rfl
    · change machine.Runs ⟨waiting old a,fun i => (popInput i).apply
          (reg (a::b::records xs) [] i)⟩ _ _
      erw [popped a (b :: records xs)]
      apply Machine.Runs.next (q := ready (update old a b)) (op := popInput)
      · cases old <;> cases a <;> cases b <;> rfl
      · erw [popped b (records xs)]
        exact ih _

/-- A real primitive run compares two stored costs, including ties.
The initialization convention and one-symbol output are the paper's own. -/
theorem compare_run (a b : Word) (h : a.length = b.length) :
    (Program.primitive machine).Runs (records (a.zip b)) (2*a.length+2)
      [decide (bitsValue a < bitsValue b)] := by
  have s := scan_run (a.zip b) false
  have result : scan false (a.zip b) = decide (bitsValue a < bitsValue b) := by
    rw [scan_order]
    simp only [Bool.and_false, Bool.or_false]
    have hc := (compareBits_exact a b h).1
    change ((orderCore (a.zip b)).result.1 = true ↔ _) at hc
    apply Bool.eq_iff_iff.mpr
    simpa using hc
  rw [result, List.length_zip, ← h, min_self] at s
  exact Program.Runs.primitive s

/-- One real minimum-cost relaxation needs no more than the sum of the two
published local bit-operation charges. The hypothesis rules out wraparound. -/
def relax (old candidate delta : Word) : Meter (List Bool) :=
  (addBits candidate delta).bind fun c =>
  (compareBits c old).bind fun better =>
  Meter.pure (if better then c else old)

theorem relax_exact (old candidate delta : Word)
    (h₁ : candidate.length = delta.length) (h₂ : candidate.length = old.length)
    (fits : bitsValue candidate + bitsValue delta < 2^candidate.length) :
    bitsValue (relax old candidate delta).result =
        min (bitsValue candidate + bitsValue delta) (bitsValue old) ∧
      (relax old candidate delta).steps = 22*candidate.length := by
  obtain ⟨len, value, fee⟩ := addBits_exact candidate delta h₁
  rw [Nat.mod_eq_of_lt fits] at value
  obtain ⟨lt_, fee'⟩ := compareBits_exact (addBits candidate delta).result old (len.trans h₂)
  rw [len] at fee'
  rw [value] at lt_
  constructor
  · change bitsValue (if (compareBits (addBits candidate delta).result old).result then _ else _) = _
    split
    next hb => rw [value, min_eq_left (lt_.mp hb).le]
    next hb =>
      have hn : ¬ bitsValue candidate + bitsValue delta < bitsValue old :=
        fun h => hb (lt_.mpr h)
      rw [min_eq_right (by omega)]
  · change (addBits candidate delta).steps + ((compareBits _ old).steps + 0) = _
    rw [fee, fee']
    omega

theorem charged_candidates (events : List Event) (xs : Frontier) (h : xs.length ≤ 2^(2^8)*2) :
    (events.foldl (fun acc e =>
      (compress (expand e acc.1), acc.2 + (expand e acc.1).length)) (xs,0)).2
      ≤ events.length * (2*(2^(2^8)*2)) := by
  let bound := 2^(2^8)*2
  have aux (es : List Event) (ys : Frontier) (n : Nat) (hy : ys.length ≤ bound) :
      (es.foldl (fun acc e =>
        (compress (expand e acc.1), acc.2 + (expand e acc.1).length)) (ys,n)).2
      ≤ n + es.length * (2*bound) := by
    induction es generalizing ys n with
    | nil => simp
    | cons e es ih =>
      have step := (one_event_expansion_length e ys).trans (Nat.mul_le_mul_left 2 hy)
      simpa only [List.foldl_cons, List.length_cons, Nat.succ_mul] using
        (ih _ (n+(expand e ys).length) (compress_length _)).trans (by omega :
          n + (expand e ys).length + es.length * (2*bound) ≤ n + (es.length * (2*bound) + 2*bound))
  simpa using aux events xs 0 h

private theorem expand_costs (e : Event) (xs : Frontier) (n : Nat)
    (h : ∀ p ∈ xs, p.2 ≤ n) (q) (hq : q ∈ expand e xs) : q.2 ≤ n+1 := by
  obtain ⟨⟨s,c⟩,hs,ht⟩ := List.mem_flatMap.mp hq
  obtain ⟨⟨k,d⟩,hd,rfl⟩ := List.mem_map.mp ht
  have hc := h (s,c) hs
  have small : d ≤ 1 := by
    cases e <;> simp only [transitions,List.mem_cons,List.not_mem_nil,or_false,
      Prod.mk.injEq] at hd <;> grind
  change c+d ≤ n+1
  exact Nat.add_le_add hc small

theorem run_costs (es : List Event) (xs : Frontier) (n : Nat)
    (h : ∀ p ∈ xs, p.2 ≤ n) (p) (hp : p ∈ run es xs) : p.2 ≤ n+es.length := by
  induction es generalizing xs n with
  | nil => simpa using h p hp
  | cons e es ih =>
    have cap (q) (hq : q ∈ compress (expand e xs)) : q.2 ≤ n+1 := by
      rcases q with ⟨k,c⟩
      exact expand_costs e xs n h (k,c) (mem_costs.mp (List.min?_mem (mem_compress.mp hq)))
    have hh := ih _ (n+1) cap hp
    simp only [List.length_cons]
    omega

theorem prospective_cost_fits (es : List Event) (key : Key) (cost : Nat)
    (hc : (key,cost) ∈ run es initial) (increment : Bool) :
    cost+increment.toNat < 2^(es.length+1) := by
  have init (p) (h : p ∈ initial) : p.2 ≤ 0 := by
    have eq : p = (singletonState true false,0) := List.mem_singleton.mp h
    rw [eq]
  have cap := run_costs es initial 0 init (key,cost) hc
  change cost ≤ 0+es.length at cap
  have hb : increment.toNat ≤ 1 := by cases increment <;> decide
  have lt := Nat.lt_two_pow_self (n := es.length+1)
  omega

#print axioms compare_run
#print axioms relax_exact
#print axioms charged_candidates
#print axioms prospective_cost_fits
end WidthPaper.ReadTwo.Counter
