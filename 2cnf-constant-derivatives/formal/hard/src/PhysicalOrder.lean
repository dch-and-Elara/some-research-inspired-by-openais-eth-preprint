import PaddedGraph

namespace CNFTrace

open Finset Crown CNFCompiler

/-- Deterministic relative order of private terminals. Integer keys may leave
gaps between blocks. The numbering closes the gaps by sorting the full list. -/
noncomputable def orderByKey [Fintype A] (key : A → Nat) :
    A ≃ Fin (Fintype.card A) := by
  classical
  let xs := (univ : Finset A).toList.mergeSort fun a b => decide (key a ≤ key b)
  have hlen : xs.length = Fintype.card A := by simp [xs]
  have hn : xs.Nodup := ((List.mergeSort_perm _ _).nodup_iff).mpr (nodup_toList _)
  have hs : Function.Surjective xs.get := by
    intro a
    apply List.mem_iff_get.mp
    simp [xs,List.mem_mergeSort]
  exact (Equiv.ofBijective xs.get ⟨List.nodup_iff_injective_get.mp hn,hs⟩).symm.trans (finCongr hlen)

def bitRank (b : Bool) : Nat := if b then 1 else 0

def binaryRank [DecidableEq W] (x y : W) (a b : Bool) : Nat :=
  if x = y then bitRank a else 2 * bitRank a + bitRank b

def rowRank [DecidableEq W] : (g : Gate W) → GateRow g → Nat
  | .const _, _ => 0
  | .not x, row => bitRank (rowInput (.not x) row x)
  | .and x y, row =>
    binaryRank x y (rowInput (.and x y) row x) (rowInput (.and x y) row y)
  | .xor x y, row =>
    binaryRank x y (rowInput (.xor x y) row x) (rowInput (.xor x y) row y)

def gateClauseRank [DecidableEq I] (c : Checked I) : GateClauseIndex c.gates → Nat
  | .inl ⟨j,row⟩ => 4*j.val + rowRank (c.gates j) row
  | .inr _ => 4*c.table.length

def publicRankOne {n k : Nat} : AddrVars (Fin n) (Fin k) → Nat
  | .inl (i,v) => 2*i.val + bitRank (!v)
  | .inr y => 2*n + y.val

def publicRankZero {n k : Nat} : ZeroVars (Fin n) (Fin k) → Nat
  | .inl p => publicRankOne p
  | .inr _ => 2*n + k

section

variable {I : Type} [Fintype I] [DecidableEq I]

def wireRank (c : Checked I) (publicRank : I → Nat) :
    Wire (I ⊕ Fin c.table.length) (GateClauseIndex c.gates) → Nat
  | .inl (.inl i) => publicRank i
  | .inl (.inr j) => Fintype.card I + j.val
  | .inr g => Fintype.card I + c.table.length + gateClauseRank c g

def physicalKey (c : Checked I) (publicRank : I → Nat) (u : PaddedVertex c) : Nat :=
  match u with
  | .inl (w,t) => 3 * wireRank c publicRank w + t.val
  | .inr j => 3 * (Fintype.card I + c.table.length + 4*c.table.length + 1) + j.val

noncomputable def physicalHelperOrder (c : Checked I) (publicRank : I → Nat) :
    Helpers c ≃ Fin (FirstCount c) :=
  orderByKey (fun u => physicalKey c publicRank (rawPrivate c u))

end
end CNFTrace
