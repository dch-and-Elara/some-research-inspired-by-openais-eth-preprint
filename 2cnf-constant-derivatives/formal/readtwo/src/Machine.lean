import Std

/-! A fixed finite-control Boolean stack model. Primitive transitions inspect
one symbol per stack and change at most one symbol per stack. A sequential
program wires the first output stack to the second input, with fresh work stacks. -/

namespace WidthPaper

abbrev Word := List Bool

inductive StackOp
  | keep | pop | push (bit : Bool)
  deriving DecidableEq

def StackOp.apply : StackOp → Word → Word
  | .keep, s => s
  | .pop, s => s.tail
  | .push b, s => b :: s

/-- The first two stacks are the input and output. Additional stacks are fixed
by the code, and every state and transition table is finite. -/
structure Machine where
  work : Nat
  states : Nat
  start : Fin states
  action : Fin states → (Fin (work + 2) → Option Bool) →
    Option (Fin states × (Fin (work + 2) → StackOp))

structure Frame (M : Machine) where
  state : Fin M.states
  stack : Fin (M.work + 2) → Word

def Machine.initial (M : Machine) (input : Word) : Frame M :=
  ⟨M.start, fun i => if i.val = 0 then input else []⟩

inductive Machine.Runs (M : Machine) : Frame M → Nat → Word → Prop
  | halt {s} (h : M.action s.state (fun i => (s.stack i).head?) = none) :
      Runs M s 1 (s.stack ⟨1, by omega⟩)
  | next {s q op steps output}
      (h : M.action s.state (fun i => (s.stack i).head?) = some (q, op))
      (later : Runs M ⟨q, fun i => (op i).apply (s.stack i)⟩ steps output) :
      Runs M s (steps + 1) output

/-- Program syntax is finite. The sequential constructor connects two
machine phases using a single transition and a shared physical stack. -/
inductive Program
  | primitive (machine : Machine)
  | then (left right : Program)

inductive Program.Runs : Program → Word → Nat → Word → Prop
  | primitive {M input steps output} (h : M.Runs (M.initial input) steps output) :
      Runs (.primitive M) input steps output
  | then {p q input intermediate output t₁ t₂}
      (left : Runs p input t₁ intermediate) (right : Runs q intermediate t₂ output) :
      Runs (.then p q) input (t₁ + 1 + t₂) output

def Program.Computes (p : Program) (f : Word → Word) (time : Word → Nat) : Prop :=
  ∀ input, ∃ steps ≤ time input, p.Runs input steps (f input)

theorem run_pipeline {p q : Program} {input intermediate output : Word}
    {s₁ s₂ b₁ b₂ : Nat}
    (left : p.Runs input s₁ intermediate) (right : q.Runs intermediate s₂ output)
    (h₁ : s₁ ≤ b₁) (h₂ : s₂ ≤ b₂) :
    ∃ steps ≤ b₁ + 1 + b₂, (Program.then p q).Runs input steps output :=
  ⟨s₁ + 1 + s₂, by omega, .then left right⟩

/-- Verification inputs are self-delimiting pairs of binary words. -/
def pairWord (x y : Word) : Word :=
  List.replicate x.length true ++ [false] ++ x ++ y

def NP (language : Word → Prop) : Prop :=
  ∃ verifier : Program, ∃ C d : Nat,
    ∀ x, language x ↔
      ∃ witness : Word, witness.length ≤ C * (x.length + 2)^d ∧
        ∃ steps ≤ C * ((pairWord x witness).length + 2)^d,
          verifier.Runs (pairWord x witness) steps [true]

/-- Integer powers avoid real-number rounding in the subpolynomial
condition. For each k the kth power is eventually bounded by n. -/
def Subpolynomial (e : Nat → Nat) : Prop :=
  ∀ k : Nat, 0 < k → ∃ N, ∀ n, N ≤ n → (e n)^k ≤ n

def Solves (p : Program) (language : Word → Prop) (time : Word → Nat) : Prop :=
  ∀ x, ∃ bit : Bool, (bit = true ↔ language x) ∧
    ∃ steps ≤ time x, p.Runs x steps [bit]

def SUBEXP (language : Word → Prop) : Prop :=
  ∀ k : Nat, 0 < k →
    ∃ p : Program, ∃ e : Nat → Nat, ∃ C d N : Nat,
      (∀ n, N ≤ n → (e n)^k ≤ n) ∧ Solves p language
        (fun x => C * (x.length + 2)^d * 2^(e x.length))

def NPNotSubsetSUBEXP : Prop :=
  ¬ ∀ language : Word → Prop, NP language → SUBEXP language

end WidthPaper
