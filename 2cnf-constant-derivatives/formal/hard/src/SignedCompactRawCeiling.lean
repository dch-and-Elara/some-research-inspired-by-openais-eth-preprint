import SignedDenseClockJoin
import SignedCompactEnterMajorant

set_option autoImplicit false

namespace WidthPaper.ReductionComplete.Normalize.CompactMaj
open FinalHard.Blocks StackWire ReadTwo SignedLift Emitter

/-- The ceiling used by the compact subprograms is itself forced by the measured
raw-clause execution. There is no additional promise about the field sizes. -/
theorem inputs_of_raw (s : SAT3) (old : PathInstance) (p : old.ValidPath) (u : old.UnitFree)
    (hne : old.clauses≠[]) (z : Bool) (g : Nat) (t : Nat) (q : Store (rawClauseWork z))
    (limit : t≤rawClauseBudget s.word.length z g)
    (R : (rawSignedClauses z g).Run ((rawSignedClauses z g).machine.initial s.word).stack t q)
    (cs : SignedBinary.ClauseState z g old p u hne q) :
    Inputs old p (SignedClockJoin.clockL old p g) (fixedStride (max 3 g))
      (s.word.length+rawClauseBudget s.word.length z g) := by
  let L := SignedClockJoin.clockL old p g
  let B := signedCopies old p g
  let U := s.word.length+rawClauseBudget s.word.length z g
  have obj (j : Bank (rawClauseWork z)) : (q j).length≤U :=
    (@bankLength_from_raw (rawClauseWork z) (rawSignedClauses z g) s.word t q R j).trans
      (Nat.add_le_add_left limit _)
  have eq : L+1=B := fixed_block (max 3 g)
    (ordered_nonempty (oldEdges old) (oldBagsOf old) (oldBagsOf_cover old p) (oldEdges_nonempty old hne))
  have bags := obj (SignedBinary.sourceOldBags z)
  rw [cs.oldBags,List.length_reverse] at bags
  have es := obj (SignedBinary.sourceSorted z)
  rw [cs.sorted,List.length_reverse] at es
  have ma := obj (rawClauseOuter z (rawMatchOut z))
  rw [cs.matching,List.length_reverse] at ma
  have b := obj (SignedBinary.sourceB z)
  rw [cs.copies,marks_len] at b
  have nb := obj (SignedBinary.sourceN z)
  rw [cs.vertices,marks_len] at nb
  change B≤U at b
  change old.n*B≤U at nb
  have n : old.n ≤ U := calc
    old.n = old.n*1 := (Nat.mul_one _).symm
    _ ≤ old.n*B := Nat.mul_le_mul_left _ (by omega)
    _ ≤ U := nb
  change Inputs old p L (fixedStride (max 3 g)) U
  refine ⟨bags,es,?_,eq.trans_le b,?_,n⟩
  · rw [eq]
    exact ma
  · rw [eq]
    exact nb

theorem rawInputCeiling_poly (z : Bool) (g : Nat) :
    StepPolynomial (fun n => n+rawClauseBudget n z g) :=
  StepPolynomial.identity.add (rawClauseBudget_poly z g)

#print axioms inputs_of_raw
#print axioms rawInputCeiling_poly
end WidthPaper.ReductionComplete.Normalize.CompactMaj