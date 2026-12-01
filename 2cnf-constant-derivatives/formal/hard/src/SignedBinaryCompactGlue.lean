import SignedBinaryAssembly

set_option autoImplicit false

namespace WidthPaper.ReductionComplete.Normalize.SignedBinary
open FinalHard.Blocks StackWire ReadTwo Emitter SignedLift

def sourceN (z : Bool) : Bank (rawClauseWork z) :=
  rawClauseOuter z (rawMatchOuter z (rawOrderOuter z (rawVerticesRead z)))
def sourceK (z : Bool) : Bank (rawClauseWork z) :=
  rawClauseOuter z (rawMatchOuter z (rawOrderOuter z (rawBudgetRead z)))
def sourceB (z : Bool) : Bank (rawClauseWork z) :=
  rawClauseOuter z (rawMatchOuter z (rawOrderOuter z (rawCopiesRead z)))
def sourceOldBags (z : Bool) : Bank (rawClauseWork z) :=
  rawClauseOuter z (rawMatchOuter z (rawOrderOuter z (rawBagsRead z)))
def sourceSorted (z : Bool) : Bank (rawClauseWork z) :=
  rawClauseOuter z (rawMatchOuter z (rawSortedRead z))

theorem liftNumbers (old : PathInstance) (p : old.ValidPath) (h : old.UnitFree) (ne : old.clauses ≠ [])
    (g : Nat) (z : Bool) :
    let b := signedCopies old p g
    let x := liftNumbered old p h ne g z
    x.n = old.n*b ∧ x.budget = (if z then b*old.budget else old.n*b-old.n+old.budget) := by
  let es := oldSorted old p
  let b := signedCopies old p g
  let L := cycleLast (max 3 g) es
  have eq : L+1 = b := fixed_block (max 3 g)
    (ordered_nonempty (oldEdges old) (oldBagsOf old) (oldBagsOf_cover old p) (oldEdges_nonempty old ne))
  change old.n*(L+1) = old.n*b ∧
    (if z then (L+1)*old.budget else old.n*(L+1)-old.n+old.budget) =
      (if z then b*old.budget else old.n*b-old.n+old.budget)
  rw [eq]
  exact ⟨rfl,rfl⟩

/-- Exact physical state the compact-bag stage receives from the existing measured
clause writer (in particular the chronological edge stream and numeric old bags). -/
structure ClauseState (z : Bool) (g : Nat) (old : PathInstance) (p : old.ValidPath)
    (u : old.UnitFree) (ne : old.clauses ≠ []) (q : Store (rawClauseWork z)) : Prop where
  rows : q (rawClauseOut z) = (numericCNFWire (rawPathClauses (liftNumbered old p u ne g z))).reverse
  matching : q (rawClauseOuter z (rawMatchOut z)) = (numericCNFWire
    (matchingRows (scheduledEdges old p) (signedCopies old p g) (fixedStride (max 3 g)))).reverse
  sorted : q (sourceSorted z) = (positiveRowsWire (scheduledEdges old p)).reverse
  copies : q (sourceB z) = marks (signedCopies old p g)
  vertices : q (sourceN z) = marks (old.n*signedCopies old p g)
  budget : q (sourceK z) = marks (if z then signedCopies old p g*old.budget else
    old.n*signedCopies old p g-old.n+old.budget)
  oldBags : q (sourceOldBags z) = (bagTable (numericBags old)).reverse

/-- Sole external producer interface at the serialization end. The compact-bag
block is run from the actual predecessor store and clean extension workspace.
This records an obligation for this block, not a hypothesis in the source paper. -/
def CompactStage (z : Bool) (g k : Nat) (A : Block (rawClauseWork z+k+2))
    (num tape : Bank (rawClauseWork z+k+2)) (extra : Nat → Nat) : Prop :=
  ∀ (s : SAT3) (old : PathInstance) (check : checkedEmitter (CanonicalTrace.prune s) z false = some old)
    (p : old.ValidPath) (ne : old.clauses ≠ []) (u : Nat) (q : Store (rawClauseWork z)),
    CNFTrace.live (CanonicalTrace.source s) →
    u ≤ rawClauseBudget s.word.length z g →
    (rawSignedClauses z g).Run ((rawSignedClauses z g).machine.initial s.word).stack u q →
    ClauseState z g old p (checkedEmitter_sound check).2.1 ne q →
    let x := liftNumbered old p (checkedEmitter_sound check).2.1 ne g z
    ∃ v ≤ extra s.word.length, ∃ r : Store (rawClauseWork z+k+2),
      A.Run (twoStores q (emptyStore k)) v r ∧
      r num = marks x.bags.length ∧ r tape = (bagTable (numericBags x)).reverse ∧
      (∀ j, r (firstBanks (rawClauseWork z) k j) = q j)

def coupled (z : Bool) (g k : Nat) (A : Block (rawClauseWork z+k+2)) : Block (rawClauseWork z+k+2) :=
  (liftBlock (firstBanks (rawClauseWork z) k) (rawSignedClauses z g)).seq A

def signedWordMachine (z : Bool) (g k : Nat) (A : Block (rawClauseWork z+k+2))
    (num tape : Bank (rawClauseWork z+k+2)) : Machine :=
  let emb := firstBanks (rawClauseWork z) k
  toWord (coupled z g k A) (emb (sourceN z)) (emb (sourceK z)) (emb (rawClauseOut z)) num tape

def signedWordCost (z : Bool) (g : Nat) (extra : Nat → Nat) (L : Nat) : Nat :=
  timeBound L (rawClauseBudget L z g+extra L)

theorem signedWordCost_poly (z : Bool) (g : Nat) {extra : Nat → Nat} (hp : StepPolynomial extra) :
    StepPolynomial (signedWordCost z g extra) :=
  timeBound_poly ((rawClauseBudget_poly z g).add hp)

set_option maxRecDepth 4096 in
/-- No promise of physical vertices, budget, numeric rows, precomputed scalar
word, or preloaded store remains. The only supplied program obligation is the
compact-bag extension on reachable states; all other fields below arise from
the already-verified run from the canonical SAT3 source bits. -/
theorem liveWord_of_compact (z : Bool) (g k : Nat) (A : Block (rawClauseWork z+k+2))
    (num tape : Bank (rawClauseWork z+k+2)) (extra : Nat → Nat)
    (compact : CompactStage z g k A num tape extra) (s : SAT3)
    (live : CNFTrace.live (CanonicalTrace.source s)) :
    ∃ old : PathInstance, ∃ check : checkedEmitter (CanonicalTrace.prune s) z false = some old,
      ∃ p : old.ValidPath, ∃ ne : old.clauses ≠ [],
      ∃ t ≤ signedWordCost z g extra s.word.length, (signedWordMachine z g k A num tape).Runs
        ((signedWordMachine z g k A num tape).initial s.word) t
        (liftNumbered old p (checkedEmitter_sound check).2.1 ne g z).word := by
  obtain ⟨old,ck,p,ne,t,ht,q,R,rows,matching,sorted,copies,nVal,kVal,oldBags⟩ :=
    rawSignedClauses_runs s z g live
  let x := liftNumbered old p (checkedEmitter_sound ck).2.1 ne g z
  let d := rawClauseWork z
  let emb := firstBanks d k
  have cs : ClauseState z g old p (checkedEmitter_sound ck).2.1 ne q :=
    ⟨rows,matching,sorted,copies,nVal,kVal,oldBags⟩
  obtain ⟨v,hv,r,S,nb,wb,keep⟩ := compact s old ck p ne t q live ht R cs
  have LV := @lift_first_run d k (rawSignedClauses z g) _ q t (emptyStore k) R
  change (liftBlock emb (rawSignedClauses z g)).Run
    (@twoStores d k ((rawSignedClauses z g).machine.initial s.word).stack (fun _ : Bank k => [])) t
    (@twoStores d k q (emptyStore k)) at LV
  rw [@twoStores_initial d k (rawSignedClauses z g) (coupled z g k A) s.word] at LV
  have PA : (coupled z g k A).Run ((coupled z g k A).machine.initial s.word).stack (t+v) r :=
    Block.seq_run LV S
  have dims := liftNumbers old p (checkedEmitter_sound ck).2.1 ne g z
  have nOK : r (emb (sourceN z)) = marks x.n := ((keep _).trans nVal).trans (congrArg marks dims.1.symm)
  have kOK : r (emb (sourceK z)) = marks x.budget := ((keep _).trans kVal).trans (congrArg marks dims.2.symm)
  exact ⟨old,ck,p,ne,toWord_runs (coupled z g k A) (emb (sourceN z)) (emb (sourceK z)) (emb (rawClauseOut z))
    num tape s.word x (t+v) (rawClauseBudget s.word.length z g+extra s.word.length) r
    (Nat.add_le_add ht hv) PA nOK kOK ((keep _).trans rows) nb wb⟩

#print axioms liftNumbers
#print axioms signedWordCost_poly
#print axioms liveWord_of_compact

end WidthPaper.ReductionComplete.Normalize.SignedBinary