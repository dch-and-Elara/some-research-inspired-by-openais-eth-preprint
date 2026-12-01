import SignedSourceWidth
import SignedBinaryCompactGlue

set_option autoImplicit false

namespace WidthPaper.ReductionComplete.Normalize

open FinalHard.Blocks StackWire ReadTwo SignedLift Emitter CNFTrace

/-- Five actual output registers at the common clock. Their addresses need not be
distinct as an assumption; they have to hold the five simultaneous values. -/
structure PhysicalSignedPorts (k : Nat) where
  vertices : Bank k
  budget : Bank k
  rows : Bank k
  bagCount : Bank k
  bagTape : Bank k

/-- All these physical stream properties are obtained in one existing execution
of the strictly checked clause producer; they are not extra data supplied by the
user, source generator or reduction oracle. -/
abbrev RetainedSignedClauses := SignedBinary.ClauseState

abbrev signedThenWork (z : Bool) (extra : Nat) := rawClauseWork z + extra + 2

abbrev signedClauseThenBags := SignedBinary.coupled

/-- A continuation from the *actual reached store* of the clause writer. It need
only forward three original words plus the two requested new bag registers. In
particular, preserving every scratch register is not an acceptance requirement. -/
def NativeBagContinuation (z : Bool) (g extra : Nat) (next : Block (signedThenWork z extra))
    (ports : PhysicalSignedPorts (signedThenWork z extra)) (cost : Nat → Nat) : Prop :=
  ∀ (s : SAT3) (_live : CNFTrace.live (CanonicalTrace.source s)) (old : PathInstance)
    (check : checkedEmitter (CanonicalTrace.prune s) z false = some old) (p : old.ValidPath)
    (hne : old.clauses ≠ []) (t : Nat) (st : Store (rawClauseWork z)),
    t ≤ rawClauseBudget s.word.length z g →
    (rawSignedClauses z g).Run ((rawSignedClauses z g).machine.initial s.word).stack t st →
    RetainedSignedClauses z g old p (checkedEmitter_sound check).2.1 hne st →
    let x := liftNumbered old p (checkedEmitter_sound check).2.1 hne g z
    ∃ u ≤ cost s.word.length, ∃ r : Store (signedThenWork z extra),
      next.Run (twoStores st (emptyStore extra)) u r ∧
      r ports.vertices = st (rawClauseOuter z (rawMatchOuter z (rawOrderOuter z (rawVerticesRead z)))) ∧
      r ports.budget = st (rawClauseOuter z (rawMatchOuter z (rawOrderOuter z (rawBudgetRead z)))) ∧
      r ports.rows = st (rawClauseOut z) ∧ r ports.bagCount = marks x.bags.length ∧
      r ports.bagTape = (bagTable (numericBags x)).reverse

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 4096 in
/-- The sole *remaining* signed producer at this interface is the native bag
continuation. Clause writing is executed, row recoding is executed, bag fields are
serialized, and the branch is selected on the raw input, all by one fixed
machine. The target and girth are program parameters, not certificates on tape. -/
theorem canonicalSigned_from_actualClauseAndBag (z : Bool) (g extra : Nat)
    (next : Block (signedThenWork z extra)) (ports : PhysicalSignedPorts (signedThenWork z extra))
    (cost : Nat → Nat) (poly : StepPolynomial cost) (bag : NativeBagContinuation z g extra next ports cost) :
    CanonicalSignedRuns z g := by
  let B := signedClauseThenBags z g extra next
  let P := SignedBinary.toWord B ports.vertices ports.budget ports.rows ports.bagCount ports.bagTape
  let T := fun L => rawClauseBudget L z g+cost L
  let S := fun L => SignedBinary.timeBound L (T L)
  have liveRun (s : SAT3) (live : CNFTrace.live (CanonicalTrace.source s)) :
      ∃ t ≤ S s.word.length, P.Runs (P.initial s.word) t (totalInstance s.word z true g).word := by
    obtain ⟨old,check,p,hne,t,ht,st,H,rows,matching,sort,cp,n,k,ob⟩ := rawSignedClauses_runs s z g live
    let x := liftNumbered old p (checkedEmitter_sound check).2.1 hne g z
    obtain ⟨u,hu,r,U,K1,K2,K3,C,W⟩ := bag s live old check p hne t st ht H
      ⟨rows,matching,sort,cp,n,k,ob⟩
    have F := lift_first_run (emptyStore extra) H
    change (liftBlock (firstBanks (rawClauseWork z) extra) (rawSignedClauses z g)).Run
      (twoStores ((rawSignedClauses z g).machine.initial s.word).stack (fun _ : Bank extra => [])) t
      (twoStores st (emptyStore extra)) at F
    rw [twoStores_initial (rawSignedClauses z g) B s.word] at F
    have BF : B.Run (B.machine.initial s.word).stack (t+u) r := Block.seq_run F U
    obtain ⟨nv,kv⟩ := SignedBinary.liftNumbers old p (checkedEmitter_sound check).2.1 hne g z
    have V := SignedBinary.toWord_runs B ports.vertices ports.budget ports.rows ports.bagCount ports.bagTape
      s.word x (t+u) (T s.word.length) r (Nat.add_le_add ht hu) BF
      ((K1.trans n).trans (congrArg marks nv.symm)) ((K2.trans k).trans (congrArg marks kv.symm))
      (K3.trans rows) C W
    rw [dispatch_lift_eq_total s z g old check p (checkedEmitter_sound check).2.1 hne]
    exact V
  have sp : StepPolynomial S := SignedBinary.timeBound_poly ((rawClauseBudget_poly z g).add poly)
  obtain ⟨D,hd⟩ := polynomialCost_powerBound (signedDispatchCost_poly g z sp)
  refine ⟨.primitive (signedDispatchMachine z g P),D,fun s => ?_⟩
  obtain ⟨t,ht,H⟩ := signedDispatchMachine_runs z g P S liveRun s
  exact ⟨t,ht.trans (hd _),.primitive H⟩

/-- The stronger frame-preserving convention of the concrete bag backend is
accepted verbatim. The generic route itself requires only the three surviving
semantic registers, even if a future in-place writer mutates other old banks. -/
theorem canonicalSigned_from_framePreservingCompact (z : Bool) (g k : Nat)
    (A : Block (rawClauseWork z+k+2)) (num tape : Bank (rawClauseWork z+k+2)) (c : Nat → Nat)
    (poly : StepPolynomial c) (hc : SignedBinary.CompactStage z g k A num tape c) :
    CanonicalSignedRuns z g := by
  let emb := firstBanks (rawClauseWork z) k
  let ports : PhysicalSignedPorts (signedThenWork z k) :=
    ⟨emb (SignedBinary.sourceN z),emb (SignedBinary.sourceK z),emb (rawClauseOut z),num,tape⟩
  apply canonicalSigned_from_actualClauseAndBag z g k A ports c poly
  intro s live old check p ne t st ht R inputs
  obtain ⟨u,hu,store,H,N,T,keep⟩ := hc s old check p ne t st live ht R inputs
  exact ⟨u,hu,store,H,keep _,keep _,keep _,N,T⟩

theorem signedNoFast_both_of_actualClauseAndBag (raw : CanonicalSATFieldHard)
    (np : NPNotSubsetSUBEXP) (g : Nat)
    (bags : ∀ z : Bool, ∃ (k : Nat) (b : Block (signedThenWork z k))
        (ports : PhysicalSignedPorts (signedThenWork z k)) (c : Nat → Nat),
      StepPolynomial c ∧ NativeBagContinuation z g k b ports c) :
    ∀ (z : Bool) (solver : Program) (a : Nat → Nat) (C d : Nat), Sublinear a →
      ¬ SolvesTarget solver (if z then 0 else 1) (SignedTargetPromise g) a C d := by
  intro z solver a C d ha
  obtain ⟨k,b,ports,c,poly,h⟩ := bags z
  exact signedNoFast_of_generated_fields raw np z g
    (canonicalSigned_from_actualClauseAndBag z g k b ports c poly h) solver a C d ha

#print axioms canonicalSigned_from_framePreservingCompact
#print axioms canonicalSigned_from_actualClauseAndBag
#print axioms signedNoFast_both_of_actualClauseAndBag

end WidthPaper.ReductionComplete.Normalize

