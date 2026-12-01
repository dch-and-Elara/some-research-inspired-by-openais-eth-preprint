import SignedClauseExact
import SchedulePullPlan

set_option autoImplicit false

namespace WidthPaper.ReductionComplete.Normalize

open FinalHard.Blocks StackWire ReadTwo SignedLift Emitter CNFTrace

def joinClauses {d : Nat} (matched rings : Bank d) : Block (d+4) :=
  pullPlan (1 : Bank 2) [⟨matched,0,by decide⟩,⟨rings,0,by decide⟩]

def joinedClausesBank (d : Nat) : Bank (d+4) := nextBanks d 2 0

theorem joinClauses_runs {d : Nat} (s : Store d) (a b : Bank d) (u v : Emitter.RawCNF)
    (ma : s a = (numericCNFWire u).reverse) (mb : s b = (numericCNFWire v).reverse) :
    ∃ q : Store (d+4), (joinClauses a b).Run (twoStores s (emptyStore 2))
      (6*(s a).length+6*(s b).length+5) q ∧
      q (joinedClausesBank d) = (numericCNFWire (u++v)).reverse ∧
      ∀ i : Bank d, q (firstBanks d 2 i) = s i := by
  let moves : List (BankPull d 2 1) := [⟨a,0,by decide⟩,⟨b,0,by decide⟩]
  let Q := pulledStore moves s (emptyStore 2)
  have R := pullPlan_runs (1 : Bank 2) moves s (emptyStore 2) rfl
  have h : pullPlanTime moves s = 6*(s a).length+6*(s b).length+5 := by
    change ((6*(s a).length+2)+(6*(s b).length+2+0))+1 = _
    omega
  rw [h] at R
  refine ⟨twoStores s Q,R,?_,?_⟩
  · rw [show twoStores s Q (joinedClausesBank d) = Q 0 from twoStores_right ..]
    simp only [Q,moves,pulledStore,List.foldl_cons,List.foldl_nil,put_here,ma,mb,
      show emptyStore 2 0 = [] from rfl,List.append_nil,numericCNFWire,List.flatMap_append,List.reverse_append]
  · intro i
    exact twoStores_left ..

abbrev rawClauseWork (z : Bool) := rawMatchWork z+4

def rawClauseOuter (z : Bool) (j : Bank (rawMatchWork z)) : Bank (rawClauseWork z) :=
  firstBanks (rawMatchWork z) 2 j

def rawClauseOut (z : Bool) : Bank (rawClauseWork z) := joinedClausesBank (rawMatchWork z)

def rawSignedClauses (z : Bool) (g : Nat) : Block (rawClauseWork z) :=
  (liftBlock (firstBanks (rawMatchWork z) 2) (rawSignedMatching z g)).seq
    (joinClauses (rawMatchOut z) (rawMatchOuter z (rawOrderOuter z (rawRingsRead z))))

def rawClauseBudget (L : Nat) (z : Bool) (g : Nat) : Nat :=
  let a := rawMatchBudget L z g
  a+(12*(L+a)+5)

theorem rawClauseBudget_poly (z : Bool) (g : Nat) :
    StepPolynomial (fun L => rawClauseBudget L z g) := by
  let p := rawMatchBudget_poly z g
  exact p.add (((StepPolynomial.constant 12).mul (StepPolynomial.identity.add p)).add (StepPolynomial.constant 5))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3800000 in
/-- The very same run on the original live SAT3 bits emits the entire
exact numeric clause stream of liftNumbered, with the original clause
order, both signs, and a polynomial clock. It does not yet emit bags. -/
theorem rawSignedClauses_runs (s : SAT3) (z : Bool) (g : Nat)
    (live : CNFTrace.live (CanonicalTrace.source s)) :
    ∃ old : PathInstance, ∃ check : checkedEmitter (CanonicalTrace.prune s) z false = some old,
      ∃ p : old.ValidPath, ∃ hn : old.clauses ≠ [],
      let x := liftNumbered old p (checkedEmitter_sound check).2.1 hn g z
      let B := signedCopies old p g
      ∃ t ≤ rawClauseBudget s.word.length z g, ∃ q : Store (rawClauseWork z),
        (rawSignedClauses z g).Run ((rawSignedClauses z g).machine.initial s.word).stack t q ∧
        q (rawClauseOut z) = (numericCNFWire (rawPathClauses x)).reverse ∧
        q (rawClauseOuter z (rawMatchOut z)) =
          (numericCNFWire (matchingRows (scheduledEdges old p) B (fixedStride (max 3 g)))).reverse ∧
        q (rawClauseOuter z (rawMatchOuter z (rawSortedRead z))) =
          (positiveRowsWire (scheduledEdges old p)).reverse ∧
        q (rawClauseOuter z (rawMatchOuter z (rawOrderOuter z (rawCopiesRead z)))) = marks B ∧
        q (rawClauseOuter z (rawMatchOuter z (rawOrderOuter z (rawVerticesRead z)))) = marks (old.n*B) ∧
        q (rawClauseOuter z (rawMatchOuter z (rawOrderOuter z (rawBudgetRead z)))) =
          marks (if z then B*old.budget else old.n*B-old.n+old.budget) ∧
        q (rawClauseOuter z (rawMatchOuter z (rawOrderOuter z (rawBagsRead z)))) =
          (bagTable (numericBags old)).reverse := by
  obtain ⟨old,check,hn,p,t,ht,q,A,mat,ord,cp,n,k,ring,bags⟩ := rawSignedMatching_runs s z g live
  let a := rawMatchOut z
  let b := rawMatchOuter z (rawOrderOuter z (rawRingsRead z))
  let B := signedCopies old p g
  let E := scheduledEdges old p
  let u := matchingRows E B (fixedStride (max 3 g))
  let v := allRingRows B old.n 0
  obtain ⟨R,T,words,keep⟩ := joinClauses_runs q a b u v mat ring
  have F := lift_first_run (emptyStore 2) A
  change (liftBlock (firstBanks (rawMatchWork z) 2) (rawSignedMatching z g)).Run
    (twoStores ((rawSignedMatching z g).machine.initial s.word).stack (fun _ : Bank 2 => [])) t
    (twoStores q (emptyStore 2)) at F
  rw [twoStores_initial (rawSignedMatching z g) (rawSignedClauses z g) s.word] at F
  have time : t+(6*(q a).length+6*(q b).length+5) ≤ rawClauseBudget s.word.length z g := by
    have na := bankLength_from_raw A a
    have nb := bankLength_from_raw A b
    dsimp only [rawClauseBudget]
    omega
  have eq := rawPathClauses_lift old p (checkedEmitter_sound check).2.1 hn g z
  refine ⟨old,check,p,hn,_,time,R,Block.seq_run F T,?_,(keep _).trans mat,
    (keep _).trans ord,(keep _).trans cp,(keep _).trans n,(keep _).trans k,(keep _).trans bags⟩
  exact words.trans (congrArg (fun C => (numericCNFWire C).reverse) eq.symm)

#print axioms joinClauses_runs
#print axioms rawSignedClauses_runs
#print axioms rawClauseBudget_poly

end WidthPaper.ReductionComplete.Normalize

