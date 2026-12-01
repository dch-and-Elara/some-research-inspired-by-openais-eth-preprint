import SignedHostMachine

set_option autoImplicit false

namespace WidthPaper.ReductionComplete.Normalize

open FinalHard.Blocks StackWire ReadTwo

def bucketRegs (cursor original bagWords : Word) (i remaining : Nat) (out : Word) : Store 12 :=
  fun j => if j = 0 then cursor else if j = 1 then original else if j = 5 then marks i
    else if j = 6 then bagWords else if j = 8 then out
    else if j = 13 then marks remaining else []

abbrev bucketMain := firstBanks 12 58

def bucketFrame (cursor original bagWords : Word) (i remaining : Nat) (out : Word) : Store 72 :=
  twoStores (bucketRegs cursor original bagWords i remaining out) (emptyStore 58)

private def heldPair (base : Store 12) (e : EdgeIds) : Store 12 :=
  put (put base 3 (marks e.1)) 4 (marks e.2)

private def cleanupPair : Block 12 :=
  (clear 3).seq ((clear 4).seq (changeOne 12 .pop))

private theorem cleanPair_runs (cursor original bagWords : Word) (i r : Nat) (out : Word)
    (e : EdgeIds) (b : Bool) :
    let s := bucketRegs cursor original bagWords i r out
    cleanupPair.Run (put (heldPair s e) 12 [b]) ((3*e.1+1)+((3*e.2+1)+2)) s := by
  dsimp only
  let s := bucketRegs cursor original bagWords i r out
  let p := put (heldPair s e) 12 [b]
  let q := put (put s 4 (marks e.2)) 12 [b]
  let t := put s 12 [b]
  have A := clear_run (3 : Bank 12) p
  have B := clear_run (4 : Bank 12) q
  have C := pop_cons_runs s 12 b
  have p3 : put p 3 [] = q := by funext j; fin_cases j <;> rfl
  have q4 : put q 4 [] = t := by funext j; fin_cases j <;> rfl
  rw [show p 3 = marks e.1 from rfl,marks_len,p3] at A
  rw [show q 4 = marks e.2 from rfl,marks_len,q4] at B
  exact Block.seq_run A (Block.seq_run B C)

private def keepRow (b : Bool) (e : EdgeIds) (out : Word) : Word :=
  if b then (numericRowWire (positiveRow e.1 e.2)).reverse++out else out

private theorem selectRow_runs (tail original bagWords : Word) (i r : Nat) (out : Word)
    (e : EdgeIds) (b : Bool) (M : Nat) (fit : e.1 ≤ M ∧ e.2 ≤ M) (ix : i ≤ M) :
    ∃ t ≤ 24*M+27,
      (Block.test (yesAt (12 : Bank 12)) writePositivePair Block.skip).Run
        (put (heldPair (bucketRegs tail original bagWords i r out) e) 12 [b]) t
        (put (heldPair (bucketRegs tail original bagWords i r (keepRow b e out)) e) 12 [b]) := by
  let s := heldPair (bucketRegs tail original bagWords i r out) e
  have f : yesAt (12 : Bank 12) (tops (put s 12 [b])) = b := by
    change yesAt 12 (tops (put s 12 (b::s 12))) = b
    exact yesAt_put 12 s b
  cases b
  · rw [show keepRow false e out = out from rfl]
    exact ⟨2,by omega,Block.test_no f (Block.skip_run _)⟩
  · -- Bank 5 contains the current scan index; pass its genuine mark length.
    let reg : Fin 3 → Nat := ![e.1,e.2,i]
    have regRead : ∀ j : Fin 3, (put s 12 [true]) (![3,4,5] j) = marks (reg j) := by
      intro j
      fin_cases j <;> rfl
    have bounds : ∀ j : Fin 3, reg j ≤ M := by
      intro j
      fin_cases j
      · exact fit.1
      · exact fit.2
      · exact ix
    obtain ⟨t,ht,A⟩ := writeTruthRows_runs [[(0,true),(1,true)]] reg (put s 12 [true])
      regRead rfl rfl M bounds (fun r hr => by rcases List.mem_singleton.mp hr with rfl; decide)
    have wordEq : numericCNFWire
        ([[(0,true),(1,true)]].map (List.map fun (j,b) => (reg j,b))) =
        numericRowWire (positiveRow e.1 e.2) := by
      change _ ++ [] = _
      exact List.append_nil _
    rw [wordEq,show put s 12 [true] 8 = out from rfl] at A
    have form : put (put s 12 [true]) 8 (keepRow true e out) =
        put (heldPair (bucketRegs tail original bagWords i r (keepRow true e out)) e) 12 [true] := by
      funext j; fin_cases j <;> rfl
    change writePositivePair.Run (put s 12 [true]) t
      (put (put s 12 [true]) 8 (keepRow true e out)) at A
    rw [form] at A
    simp only [List.length_singleton,Nat.mul_one] at ht
    exact ⟨t+1,by omega,Block.test_yes f A⟩

def hostVisit (bags : List (List Nat)) (U : Nat) : Nat :=
  let K := pairHostCost bags U U U+10*(bags.length+U)+39
  187*K+35*U+120

def stableBucketStep : Block 72 :=
  (liftBlock bucketMain readPositivePair).seq
    ((pairHostTest (d:=12) 6 3 4 5 12).seq
      (liftBlock bucketMain ((Block.test (yesAt (12 : Bank 12)) writePositivePair Block.skip).seq cleanupPair)))

private theorem pairHostCost_mono (bags : List (List Nat)) (a b U : Nat)
    (h₁ : a ≤ U) (h₂ : b ≤ U) : pairHostCost bags a b U ≤ pairHostCost bags U U U := by
  unfold pairHostCost vectorCost
  omega

set_option maxHeartbeats 2100000 in
theorem stableBucketStep_runs (e : EdgeIds) (tail original : Word) (bags : List (List Nat))
    (i r U : Nat) (out : Word) (fit : e.1 ≤ U ∧ e.2 ≤ U) (idx : i ≤ U)
    (bagFit : ∀ b ∈ bags, ∀ u ∈ b, u ≤ U) :
    ∃ t ≤ hostVisit bags U,
      stableBucketStep.Run
        (bucketFrame (numericRowWire (positiveRow e.1 e.2)++tail) original (bagTable bags).reverse i r out)
        t (bucketFrame tail original (bagTable bags).reverse i r (keepRow (decide (hostOrdinal bags e=i)) e out)) := by
  let w := (bagTable bags).reverse
  let s := bucketRegs (numericRowWire (positiveRow e.1 e.2)++tail) original w i r out
  let p := heldPair (bucketRegs tail original w i r out) e
  have A := readPositivePair_runs s e tail rfl rfl rfl
  have same : put (put (put s 0 tail) 3 (marks e.1)) 4 (marks e.2) = p := by
    funext j; fin_cases j <;> rfl
  rw [same] at A
  let b := decide (hostOrdinal bags e=i)
  obtain ⟨t,ht,B⟩ := pairHostTest_runs p 6 3 4 5 12 bags e i U rfl rfl rfl rfl bagFit
  have flag : put p 12 (b::p 12) = put p 12 [b] := rfl
  rw [flag] at B
  obtain ⟨l,hl,C⟩ := selectRow_runs tail original w i r out e b U fit idx
  have D := cleanPair_runs tail original w i r (keepRow b e out) e b
  have fst := lift_first_run (emptyStore 58) A
  have last := lift_first_run (emptyStore 58) (Block.seq_run C D)
  have cost := pairHostCost_mono bags e.1 e.2 U fit.1 fit.2
  refine ⟨2*(e.1+e.2)+12+(t+(l+((3*e.1+1)+((3*e.2+1)+2)))),?_,
    Block.seq_run fst (Block.seq_run B last)⟩
  dsimp only [hostVisit]
  omega

def stableBucket : Block 72 := Block.loop (nonempty (bucketMain 0)) stableBucketStep

theorem stableBucket_runs (edges : List EdgeIds) (original : Word) (bags : List (List Nat))
    (i r U : Nat) (out : Word) (idx : i ≤ U)
    (fit : ∀ e ∈ edges, e.1 ≤ U ∧ e.2 ≤ U)
    (bagFit : ∀ b ∈ bags, ∀ v ∈ b, v ≤ U) :
    ∃ t ≤ (hostVisit bags U+1)*edges.length+1,
      stableBucket.Run
        (bucketFrame (positiveRowsWire edges) original (bagTable bags).reverse i r out) t
        (bucketFrame [] original (bagTable bags).reverse i r
          ((positiveRowsWire (edges.filter (fun e => decide (hostOrdinal bags e=i)))).reverse++out)) := by
  induction edges generalizing out with
  | nil =>
    have test : nonempty (bucketMain 0) (tops (bucketFrame [] original (bagTable bags).reverse i r out)) = false := rfl
    exact ⟨1,by simp,Block.loop_done test⟩
  | cons e es ih =>
    let w := (bagTable bags).reverse
    let flag := decide (hostOrdinal bags e=i)
    obtain ⟨u,hu,A⟩ := stableBucketStep_runs e (positiveRowsWire es) original bags i r U out
      (fit e List.mem_cons_self) idx bagFit
    obtain ⟨v,hv,B⟩ := ih (keepRow flag e out) (fun x hx => fit x (List.mem_cons_of_mem _ hx))
    have yes : nonempty (bucketMain 0) (tops (bucketFrame (positiveRowsWire (e::es)) original w i r out)) = true := rfl
    have T := Block.loop_step yes A B
    refine ⟨u+v+1,?_,?_⟩
    · rw [List.length_cons,Nat.mul_succ]
      omega
    · by_cases yes : hostOrdinal bags e=i
      · simp only [List.filter_cons,decide_eq_true yes,if_true,positiveRow_cons,
          List.reverse_append,List.append_assoc]
        simpa only [flag,keepRow,decide_eq_true yes,if_true] using T
      · simp only [List.filter_cons,decide_eq_false yes]
        simpa only [flag,keepRow,decide_eq_false yes,if_false] using T

private def advanceBucket : Block 12 :=
  Block.atom (fun _ j => if j=5 then .push true else if j=13 then .pop else .keep)

private theorem advanceBucket_runs (cursor orig bagWords : Word) (i r : Nat) (out : Word) :
    advanceBucket.Run (bucketRegs cursor orig bagWords i (r+1) out) 2
      (bucketRegs cursor orig bagWords (i+1) r out) := by
  have A := Block.atom_run (k:=12) (fun _ j => if j=5 then .push true else if j=13 then .pop else .keep)
    (bucketRegs cursor orig bagWords i (r+1) out)
  have e : update (fun j => if j=5 then .push true else if j=13 then .pop else .keep)
      (bucketRegs cursor orig bagWords i (r+1) out) = bucketRegs cursor orig bagWords (i+1) r out := by
    funext j; fin_cases j <;> rfl
  exact e ▸ A

private def refillBucket : Block 12 := copyForward 1 0 9

private theorem refillBucket_runs (orig bagWords : Word) (i r : Nat) (out : Word) :
    refillBucket.Run (bucketRegs [] orig bagWords i r out) (6*orig.length+2)
      (bucketRegs orig orig bagWords i r out) := by
  let s := bucketRegs [] orig bagWords i r out
  have A := copyForward_runs (1 : Bank 12) 0 9 (by decide) (by decide) (by decide) s rfl
  rw [show s 1 = orig from rfl,show s 0 = [] from rfl,List.append_nil] at A
  have put0 : put s 0 orig = bucketRegs orig orig bagWords i r out := by
    funext j; fin_cases j <;> rfl
  rwa [put0] at A

private def stableOrderStep : Block 72 :=
  (liftBlock bucketMain refillBucket).seq (stableBucket.seq (liftBlock bucketMain advanceBucket))

def stableHostOrder : Block 72 := Block.loop (nonempty (bucketMain 13)) stableOrderStep

def bucketSuffix (key : EdgeIds → Nat) (edges : List EdgeIds) (i r : Nat) : List EdgeIds :=
  (List.range r).flatMap fun j => edges.filter (fun e => decide (key e=i+j))

private theorem bucketSuffix_succ (key : EdgeIds → Nat) (edges : List EdgeIds) (i r : Nat) :
    bucketSuffix key edges i (r+1) =
      edges.filter (fun e => decide (key e=i)) ++ bucketSuffix key edges (i+1) r := by
  simp only [bucketSuffix,List.range_succ_eq_map,List.flatMap_cons,List.flatMap_map,Nat.add_zero]
  congr 1
  apply List.flatMap_congr
  intro j _
  rw [show i+(j+1) = i+1+j by omega]

theorem bucketSuffix_zero (key : EdgeIds → Nat) (edges : List EdgeIds) (r : Nat) :
    bucketSuffix key edges 0 r = hostBuckets key r edges := by
  simp [bucketSuffix,hostBuckets]

theorem positiveRowsWire_append (a b : List EdgeIds) :
    positiveRowsWire (a++b) = positiveRowsWire a++positiveRowsWire b := by
  simp only [positiveRowsWire,positiveRows,numericCNFWire,List.map_append,List.flatMap_append]

def stableOrderBudget (bags : List (List Nat)) (U L E T : Nat) : Nat :=
  (6*L+(hostVisit bags U+1)*E+6)*T+1

/-- A bounded physical scan from an ordinary edge tape. For each old bag
index the machine selects those rows whose earliest physical host is that
index, preserving old edge order within every bucket. -/
theorem stableHostOrder_runs (edges : List EdgeIds) (bags : List (List Nat))
    (i r U : Nat) (out : Word) (idx : i+r ≤ U)
    (fit : ∀ e ∈ edges, e.1 ≤ U ∧ e.2 ≤ U)
    (bagFit : ∀ b ∈ bags, ∀ v ∈ b, v ≤ U) :
    let orig := positiveRowsWire edges
    ∃ t ≤ stableOrderBudget bags U orig.length edges.length r,
      stableHostOrder.Run (bucketFrame [] orig (bagTable bags).reverse i r out) t
        (bucketFrame [] orig (bagTable bags).reverse (i+r) 0
          ((positiveRowsWire (bucketSuffix (hostOrdinal bags) edges i r)).reverse++out)) := by
  dsimp only
  let orig := positiveRowsWire edges
  let w := (bagTable bags).reverse
  induction r generalizing i out with
  | zero =>
    have stop : nonempty (bucketMain 13) (tops (bucketFrame [] orig w i 0 out)) = false := rfl
    exact ⟨1,by simp [stableOrderBudget],by
      simpa only [Nat.add_zero,bucketSuffix,List.range_zero,List.flatMap_nil,
        show positiveRowsWire [] = [] from rfl,List.reverse_nil,List.nil_append] using
          (show stableHostOrder.Run (bucketFrame [] orig w i 0 out) 1
            (bucketFrame [] orig w i 0 out) from Block.loop_done stop)⟩
  | succ r ih =>
    let chosen := edges.filter (fun e => decide (hostOrdinal bags e=i))
    let s := (positiveRowsWire chosen).reverse++out
    have A := lift_first_run (emptyStore 58) (refillBucket_runs orig w i (r+1) out)
    obtain ⟨u,hu,B⟩ := stableBucket_runs edges orig bags i (r+1) U out (by omega) fit bagFit
    have C := lift_first_run (emptyStore 58) (advanceBucket_runs [] orig w i r s)
    have first := Block.seq_run A (Block.seq_run B C)
    obtain ⟨v,hv,D⟩ := ih (i+1) s (by omega)
    have yes : nonempty (bucketMain 13) (tops (bucketFrame [] orig w i (r+1) out)) = true := rfl
    have run := Block.loop_step yes first D
    refine ⟨6*orig.length+2+(u+2)+v+1,?_,?_⟩
    · simp only [stableOrderBudget,Nat.mul_succ] at *
      dsimp only [orig]
      omega
    · rw [bucketSuffix_succ,positiveRowsWire_append,List.reverse_append,List.append_assoc]
      rw [show i+(r+1) = i+1+r by omega]
      exact run

#print axioms stableBucketStep_runs
#print axioms stableHostOrder_runs

end WidthPaper.ReductionComplete.Normalize

