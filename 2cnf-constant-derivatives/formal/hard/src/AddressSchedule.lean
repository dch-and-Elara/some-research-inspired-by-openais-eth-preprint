import ScheduleCore
import SourceInput
import ZeroAddress

namespace CNFTrace

open Finset CNFCompiler

structure Pins (I : Type) (n k : Nat) where
  selector : Fin n → Bool → I
  address : Fin k → I

def onePins (n k : Nat) : Pins (AddrVars (Fin n) (Fin k)) n k :=
  ⟨fun i v => .inl (i,v), Sum.inr⟩

def zeroPins (n k : Nat) : Pins (ZeroVars (Fin n) (Fin k)) n k :=
  ⟨fun i v => .inl (.inl (i,v)), fun j => .inl (.inr j)⟩

def selectBit (pin : I) (want : Bool) : Builder I (Register I) :=
  if want then pure (.inl pin) else emit (.not (.inl pin))

def addressAnd (pin : Fin k → I) (j : Fin (2^k)) : List (Fin k) → Register I →
    Builder I (Register I)
  | [], acc => pure acc
  | y :: ys, acc => do
    let sel ← selectBit (pin y) (j.val.testBit y.val)
    let acc' ← emit (.and acc sel)
    addressAnd pin j ys acc'

def addressEq (pin : Fin k → I) (j : Fin (2^k)) : Builder I (Register I) := do
  let one ← emit (.const true)
  addressAnd pin j (List.finRange k) one

def xorRows (pin : Fin k → I) : List (Fin (2^k)) → Register I → Builder I (Register I)
  | [], acc => pure acc
  | j :: js, acc => do
    let eq ← addressEq pin j
    let acc' ← emit (.xor acc eq)
    xorRows pin js acc'

def rowHits (rows : Fin (2^k) → Finset (Fin n × Bool)) (i : Fin n) (v : Bool) :
    List (Fin (2^k)) :=
  (List.finRange (2^k)).filter fun j => decide ((i,v) ∈ rows j)

def excludes (p : Pins I n k) (rows : Fin (2^k) → Finset (Fin n × Bool))
    (i : Fin n) (v : Bool) : Builder I (Register I) := do
  let one ← emit (.const true)
  xorRows p.address (rowHits rows i v) one

def failureFactor (p : Pins I n k) (rows : Fin (2^k) → Finset (Fin n × Bool))
    (i : Fin n) : Builder I (Register I) := do
  let ga ← excludes p rows i true
  let partA ← emit (.and (.inl (p.selector i true)) ga)
  let gb ← excludes p rows i false
  let partB ← emit (.and (.inl (p.selector i false)) gb)
  emit (.xor partA partB)

def scanOne (p : Pins I n k) (rows : Fin (2^k) → Finset (Fin n × Bool)) :
    List (Fin n) → Register I → Register I → Builder I (Register I × Register I)
  | [], left, right => pure (left,right)
  | i :: rest, left, right => do
    let factor ← emit (.xor (.inl (p.selector i true)) (.inl (p.selector i false)))
    let left' ← emit (.and left factor)
    let failure ← failureFactor p rows i
    let right' ← emit (.and right failure)
    scanOne p rows rest left' right'

def scanZero (p : Pins I n k) (rows : Fin (2^k) → Finset (Fin n × Bool)) :
    List (Fin n) → Register I → Register I → Register I →
      Builder I (Register I × Register I × Register I)
  | [], prod, omitted, right => pure (prod,omitted,right)
  | i :: rest, prod, omitted, right => do
    let pair ← emit (.and (.inl (p.selector i true)) (.inl (p.selector i false)))
    let x ← emit (.and pair omitted)
    let omitted' ← emit (.xor x prod)
    let prod' ← emit (.and pair prod)
    let failure ← failureFactor p rows i
    let right' ← emit (.and right failure)
    scanZero p rows rest prod' omitted' right'

def andAddress (pin : Fin k → I) : List (Fin k) → Register I → Builder I (Register I)
  | [], acc => pure acc
  | y :: ys, acc => do
    let acc' ← emit (.and acc (.inl (pin y)))
    andAddress pin ys acc'

/-- Ordered gate schedule, with exactly the two running products of the one-target emitter. -/
def programOne (p : Pins I n k) (rows : Fin (2^k) → Finset (Fin n × Bool)) :
    Builder I (Register I) := do
  let left ← emit (.const true)
  let right ← emit (.const true)
  let (l,r) ← scanOne p rows (List.finRange n) left right
  emit (.xor l r)

/-- The initial unused ONE and the two old-register reads are retained from the zero emitter. -/
def programZero (p : Pins I n k) (tag : I) (rows : Fin (2^k) → Finset (Fin n × Bool)) :
    Builder I (Register I) := do
  let _ ← emit (.const true)
  let right ← emit (.const true)
  let prod ← emit (.const true)
  let omitted ← emit (.const false)
  let (_,t,r) ← scanZero p rows (List.finRange n) prod omitted right
  let tagged ← emit (.and t (.inl tag))
  let guarded ← andAddress p.address (List.finRange k) tagged
  emit (.xor guarded r)

def emittedOne (s : WidthPaper.SAT3) (h : 0 < (normalized s).length) :=
  (programOne (onePins s.n (addressWidth s)) (rowClause s h)).run []

def emittedZero (s : WidthPaper.SAT3) (h : 0 < (normalized s).length) :=
  (programZero (zeroPins s.n (addressWidth s)) (.inr ()) (rowClause s h)).run []

end CNFTrace
