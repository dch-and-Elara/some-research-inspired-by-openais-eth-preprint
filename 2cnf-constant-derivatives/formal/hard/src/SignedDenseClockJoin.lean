import SignedDenseEventAfter
import SignedBinaryCompactGlue

set_option autoImplicit false

namespace WidthPaper.ReductionComplete.Normalize.SignedClockJoin
open FinalHard.Blocks StackWire ReadTwo SignedLift Emitter CopyParity.CNF CNFLayout

abbrev clockL (x : PathInstance) (p : x.ValidPath) (g : Nat) :=
  cycleLast (max 3 g) (oldSorted x p)
abbrev clockT (x : PathInstance) (p : x.ValidPath) (g : Nat) :=
  tickCount x.n (clockL x p g) x.bags.length (oldSorted x p).length
abbrev treeHosts (x : PathInstance) (p : x.ValidPath) (u : x.UnitFree) :=
  hostsFromOldBags (oldEdges x) (oldBagsOf x) (oldBagsOf_cover x p) (oldEdges_loopless x u)
abbrev clockW (x : PathInstance) (p : x.ValidPath) (u : x.UnitFree) (h : x.clauses ≠ []) (g : Nat) :
    Walk (Fin x.n) (clockL x p g) (clockT x p g) :=
  timedWalk (fixedStride_min (max 3 g)) (degree_le_max (oldSorted x p))
    (fixed_block (max 3 g)
      (ordered_nonempty (oldEdges x) (oldBagsOf x) (oldBagsOf_cover x p) (oldEdges_nonempty x h))) (treeHosts x p u)
abbrev clockEdge (x : PathInstance) (p : x.ValidPath) (u : x.UnitFree) (g : Nat) :
    Fin (oldSorted x p).length → Fin (clockT x p g) :=
  edgeTick (L:=clockL x p g) (s:=fixedStride (max 3 g)) (Δ:=maxDegree (oldSorted x p)) (treeHosts x p u)

theorem originalBags (x : PathInstance) (p : x.ValidPath) (u : x.UnitFree) (h : x.clauses ≠ [])
    (g : Nat) (z : Bool) :
    numericBags (liftNumbered x p u h g z) =
      (List.ofFn (explicitBag (compactWalk (clockW x p u h g) (clockEdge x p u g)))).map
        (List.map (fun a => (numbering x.n (clockL x p g) a).val)) := by
  change (((List.ofFn _).map (List.map (numbering x.n (clockL x p g)))).map (List.map Fin.val)) = _
  simp only [List.map_map,Function.comp_def]

def port (d : Nat) (j : Bank 118) : Bank (d+120) := nextBanks d 118 j
def finish {d : Nat} (U : Block (d+120)) : Block (d+158) :=
  (liftBlock (firstBanks (d+120) 36) U).seq
    (DenseBagScan.after (port d 20) (port d 21) (port d 22) (port d 10))

def number (d : Nat) : Bank (d+158) := DenseBagScan.bagCount (d+120)
def table (d : Nat) : Bank (d+158) := DenseBagScan.bagWord (d+120)

def stepBound (z : Bool) (g : Nat) (e : Nat → Nat) (L : Nat) :=
  e L + DenseBagScan.bound (L+rawClauseBudget L z g+e L)

/-- Substitution of one positive scalar polynomial bound inside another, without requiring its
certified real-time function to be monotone. -/
theorem polynomial_subst {a b : Nat → Nat} (pa : StepPolynomial a) (pb : StepPolynomial b) :
    StepPolynomial (fun n => a (b n)) := by
  obtain ⟨A,i,ha⟩ := pa
  obtain ⟨B,j,hb⟩ := pb
  refine ⟨A*(B+1)^i,j*i,fun n => ?_⟩
  have one : 1 ≤ (n+1)^j := Nat.one_le_pow _ _ (by omega)
  have h : b n+1 ≤ (B+1)*(n+1)^j := by
    rw [Nat.add_mul,Nat.one_mul]
    exact Nat.add_le_add (hb _) one
  calc
    a (b n) ≤ A*(b n+1)^i := ha _
    _ ≤ A*((B+1)*(n+1)^j)^i := Nat.mul_le_mul_left A (Nat.pow_le_pow_left h i)
    _ = A*(B+1)^i*(n+1)^(j*i) := by rw [Nat.mul_pow,Nat.pow_mul]; ac_rfl

theorem stepBound_poly (z : Bool) (g : Nat) {e : Nat → Nat} (hp : StepPolynomial e) :
    StepPolynomial (stepBound z g e) :=
  hp.add (polynomial_subst DenseBagScan.bound_poly
    ((StepPolynomial.identity.add (rawClauseBudget_poly z g)).add hp))

/-- Exactly the four reachability assertions the upstream physical writer supplies, at its
specified real output addresses and on a measured continuation from the clause stage. There
is no hypothesis on raw input dimensions, preloaded snapshots or table size. -/
def SeedStage (z : Bool) (g : Nat) (U : Block (rawClauseWork z+120)) (e : Nat → Nat) : Prop :=
  ∀ (s : SAT3) (old : PathInstance) (ck : checkedEmitter (CanonicalTrace.prune s) z false = some old)
    (p : old.ValidPath) (ne : old.clauses ≠ []) (t : Nat) (q : Store (rawClauseWork z)),
    CNFTrace.live (CanonicalTrace.source s) → t ≤ rawClauseBudget s.word.length z g →
    (rawSignedClauses z g).Run ((rawSignedClauses z g).machine.initial s.word).stack t q →
    SignedBinary.ClauseState z g old p (checkedEmitter_sound ck).2.1 ne q →
    let un := (checkedEmitter_sound ck).2.1
    let w := clockW old p un ne g
    let edge := clockEdge old p un g
    let ds := scheduleEndpoints w edge
    let d := rawClauseWork z
    ∃ v ≤ e s.word.length, ∃ r : Store (d+120), U.Run (twoStores q (emptyStore 118)) v r ∧
      r (port d 20)=(intervalTable (scheduleIntervals w)).reverse ∧
      r (port d 21)=(vertexRecords ds).reverse ∧ r (port d 22)=marks ds.length ∧
      r (port d 10)=marks (clockT old p g) ∧ ∀ j, r (firstBanks d 118 j)=q j

private theorem frameEq {d : Nat} (q : Store d) :
    @twoStores (d+120) 36 (twoStores q (emptyStore 118)) (emptyStore 36) =
      twoStores q (emptyStore 156) := by
  funext j
  by_cases g : j.val<d+2
  · have b : j.val<d+120+2 := by omega
    simp [twoStores,g,b]
  · by_cases b : j.val<d+120+2 <;> simp [twoStores,g,b,emptyStore]

private theorem initCap {d : Nat} (q : Store d) (M : Nat) (cap : boundedStore q M) :
    boundedStore (twoStores q (emptyStore 118)) M := by
  intro j
  unfold twoStores
  split
  · apply cap
  · simp only [emptyStore,List.length_nil,Nat.zero_le]

set_option maxRecDepth 2048 in
theorem finish_runs {d N L H M : Nat} (W : Walk (Fin N) L H) (edge : Fin M → Fin H)
    (U : Block (d+120)) (q : Store d) (r : Store (d+120)) (v b k : Nat)
    (cap0 : boundedStore q b) (capT : v ≤ k)
    (P : U.Run (twoStores q (emptyStore 118)) v r)
    (I : r (port d 20)=(intervalTable (scheduleIntervals W)).reverse)
    (E : r (port d 21)=(vertexRecords (scheduleEndpoints W edge)).reverse)
    (C : r (port d 22)=marks (scheduleEndpoints W edge).length)
    (H0 : r (port d 10)=marks H) (kp : ∀ j, r (firstBanks d 118 j)=q j) :
    let bs := (List.ofFn (explicitBag (compactWalk W edge))).map (List.map (fun p => (numbering N L p).val))
    ∃ u ≤ k+DenseBagScan.bound (b+k), ∃ s : Store (d+158),
      (@finish d U).Run (twoStores q (emptyStore 156)) u s ∧
      s (number d)=marks bs.length ∧ s (table d)=(bagTable bs).reverse ∧
      ∀ j, s (firstBanks d 156 j)=q j := by
  dsimp only
  have cap := initCap q b cap0
  have cr : boundedStore r (b+k) := fun j => (grow_on_bank P j).trans (Nat.add_le_add (cap j) capT)
  obtain ⟨u,hu,q',R,w,n,keep⟩ := DenseBagScan.after_compact W edge r _ _ _ _ (b+k) cr I E C H0
  have run := @lift_first_run (d+120) 36 U (twoStores q (emptyStore 118)) r v (emptyStore 36) P
  rw [frameEq] at run
  refine ⟨v+u,Nat.add_le_add capT hu,q',Block.seq_run run R,n,w,?_⟩
  intro j
  exact (keep (firstBanks d 118 j)).trans (kp j)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 480000 in
/-- The four physical tapes and their clock certify the entire canonical compact table and count.
No runtime or input-size bound for the subsequent scan is assumed: both are derived from the
combined run on the original word. -/
theorem compact_of_seed (z : Bool) (g : Nat) (U : Block (rawClauseWork z+120))
    (e : Nat → Nat) (seed : SeedStage z g U e) :
    SignedBinary.CompactStage z g 156 (@finish (rawClauseWork z) U) (number (rawClauseWork z)) (table (rawClauseWork z))
      (stepBound z g e) := by
  intro s old ck p ne t q live oldTime R actual
  let u := (checkedEmitter_sound ck).2.1
  let W := clockW old p u ne g
  let edge := clockEdge old p u g
  obtain ⟨v,hv,r,P,I,E,C,H,kp⟩ := seed s old ck p ne t q live oldTime R actual
  have cap : boundedStore q (s.word.length+rawClauseBudget s.word.length z g) := fun j =>
    (@bankLength_from_raw (rawClauseWork z) (rawSignedClauses z g) s.word t q R j).trans (Nat.add_le_add_left oldTime _)
  obtain ⟨time,ht,out,run,n,w,keep⟩ := @finish_runs (rawClauseWork z) _ _ _ _ W edge U q r v
    (s.word.length+rawClauseBudget s.word.length z g) (e s.word.length) cap hv P I E C H kp
  let x := liftNumbered old p u ne g z
  have bs := originalBags old p u ne g z
  have nn : (numericBags x).length=x.bags.length := List.length_map ..
  have count : out (number (rawClauseWork z))=marks x.bags.length :=
    (n.trans (congrArg (fun l => marks (List.length l)) bs.symm)).trans (congrArg marks nn)
  have word : out (table (rawClauseWork z))=(bagTable (numericBags x)).reverse :=
    w.trans (congrArg (fun l => (bagTable l).reverse) bs.symm)
  exact ⟨time,ht,out,run,count,word,keep⟩

#print axioms originalBags
#print axioms stepBound_poly
#print axioms compact_of_seed
end WidthPaper.ReductionComplete.Normalize.SignedClockJoin