import Machine
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

namespace WidthPaper

open scoped BigOperators

structure Literal (n : Nat) where
  index : Fin n
  sign : Bool
  deriving DecidableEq

def Literal.eval {n : Nat} (l : Literal n) (a : Fin n → Bool) : Bool :=
  a l.index == l.sign

structure SAT3 where
  n : Nat
  clauses : List (List (Literal n))
  sizeClause : ∀ c ∈ clauses, c.length ≤ 3

def SAT3.yes (s : SAT3) : Prop :=
  ∃ a : Fin s.n → Bool, ∀ c ∈ s.clauses, ∃ l ∈ c, l.eval a = true

structure PathInstance where
  n : Nat
  clauses : List (Literal n × Literal n)
  budget : Nat
  bags : List (List (Fin n))

def PathInstance.width (x : PathInstance) : Nat :=
  x.bags.foldl (fun w b => max w b.length) 0 - 1

def PathInstance.eval (x : PathInstance) (a : Fin x.n → Bool) : Bool :=
  x.clauses.all fun (l, r) => l.eval a || r.eval a

def PathInstance.incidence (x : PathInstance) (i : Fin x.n) : Nat :=
  (x.clauses.flatMap fun (l, r) => [l.index, r.index]).count i

def PathInstance.ReadAtMost (x : PathInstance) (d : Nat) : Prop :=
  ∀ i, x.incidence i ≤ d

def PathInstance.Positive (x : PathInstance) : Prop :=
  ∀ c ∈ x.clauses, c.1.sign = true ∧ c.2.sign = true

def PathInstance.UnitFree (x : PathInstance) : Prop :=
  ∀ c ∈ x.clauses, c.1.index ≠ c.2.index

def PathInstance.Bipartite (x : PathInstance) : Prop :=
  ∃ colour : Fin x.n → Bool, ∀ c ∈ x.clauses,
    colour c.1.index ≠ colour c.2.index

def PathInstance.ValidPath (x : PathInstance) : Prop :=
  (∀ v, ∃ i : Fin x.bags.length, v ∈ x.bags.get i) ∧
  (∀ c ∈ x.clauses, ∃ i : Fin x.bags.length,
    c.1.index ∈ x.bags.get i ∧ c.2.index ∈ x.bags.get i) ∧
  (∀ v (i j k : Fin x.bags.length), i ≤ j → j ≤ k →
    v ∈ x.bags.get i → v ∈ x.bags.get k → v ∈ x.bags.get j)

noncomputable def PathInstance.derivative (x : PathInstance) (s : Finset (Fin x.n))
    (a : Fin x.n → Bool) : ZMod 2 :=
  ∑ b : Fin x.n → Bool,
    if (∀ i ∉ s, b i = a i) ∧ x.eval b = true then 1 else 0

def PathInstance.yes (target : ZMod 2) (x : PathInstance) : Prop :=
  ∃ s : Finset (Fin x.n), s.Nonempty ∧ s.card ≤ x.budget ∧
    ∀ a : Fin x.n → Bool, x.derivative s a = target

/-- A length prefix for each binary numeral. Boolean lists in the field and
the sign bits below are written literally on the input stack. -/
def natWord (n : Nat) : Word :=
  let ds := (Nat.toDigits 2 n).map (· == '1')
  List.replicate ds.length true ++ [false] ++ ds

def listWord {α : Type} (item : α → Word) (xs : List α) : Word :=
  natWord xs.length ++ xs.flatMap item

def literalWord {n : Nat} (l : Literal n) : Word :=
  l.sign :: natWord l.index.val

def SAT3.word (s : SAT3) : Word :=
  natWord s.n ++ listWord (listWord literalWord) s.clauses

def PathInstance.word (x : PathInstance) : Word :=
  natWord x.n ++ natWord x.budget ++
    listWord (fun (l, r) => literalWord l ++ literalWord r) x.clauses ++
    listWord (listWord (fun v => natWord v.val)) x.bags

def SAT3Language (w : Word) : Prop := ∃ s : SAT3, s.word = w ∧ s.yes

def TargetBound (a : Nat → Nat) (C d : Nat) (x : PathInstance) : Nat :=
  C * (x.word.length + 2)^d * 2^(2^(a x.width))

/-- Correctness on well-formed promise instances is sufficient for a lower
bound. Each input string contains the actual emitted decomposition. -/
def SolvesTarget (p : Program) (target : ZMod 2) (promise : PathInstance → Prop)
    (a : Nat → Nat) (C d : Nat) : Prop :=
  ∀ x, x.ValidPath → promise x → ∃ bit : Bool, (bit = true ↔ x.yes target) ∧
    ∃ steps ≤ TargetBound a C d x, p.Runs x.word steps [bit]

end WidthPaper
