import SignedClockFrames
import SignedTickSemantics
import SignedOrderedComparison
import RawSignedMatching

set_option autoImplicit false

namespace WidthPaper.ReductionComplete.Normalize

open FinalHard.Blocks StackWire ReadTwo SignedLift

private abbrev clockLeft := firstBanks 12 68

private def windowBranch (right : Bool) : Block 82 :=
  liftBlock (firstBanks 42 38) (oldWindowCarry (d:=12) 0 3 6 right)

private def compareBranch : Block 82 :=
  liftBlock (firstBanks 26 54) (lessAfter (d:=12) 5 4 8)

private def pushOffset (src : Bank 12) : Block 82 :=
  liftBlock clockLeft ((copyForward src 7 9).seq (changeOne 7 (.push true)))

private def middleBranch : Block 82 :=
  (indexedHostCarry 1 0 5 (6 : Bank 12)).seq (pushOffset 5)

private def exitBranch : Block 82 :=
  (windowBranch true).seq (pushOffset 4)

/-- The initial register convention is 0: reverse old bags; 1: reverse
host-ordered edge tape; 2: local slot; 3: old vertex; 4: edge count;
5: actual deadline. The block commits host/phase in 6 and 7 and restores
the two auxiliary registers and complete reusable workspace. -/
private def selectNonzero : Block 82 :=
  compareBranch.seq ((Block.test (yesAt (clockLeft 8)) middleBranch exitBranch).seq
    (liftBlock clockLeft (clear 8)))

def selectClockSite : Block 82 :=
  Block.test (nonempty (clockLeft 2)) selectNonzero (windowBranch false)

private theorem extendWindow (s : Store 12) :
    @twoStores 42 38 (twoStores s (emptyStore 28)) (emptyStore 38) =
      twoStores s (emptyStore 68) := by
  funext i
  by_cases h : i.val < 14
  · have a : i.val < 44 := by omega
    simp [twoStores,h,a]
  · by_cases a : i.val < 44 <;> simp [twoStores,h,a,emptyStore]

private theorem extendComparison (s : Store 12) :
    @twoStores 26 54 (twoStores s (emptyStore 12)) (emptyStore 54) =
      twoStores s (emptyStore 68) := by
  funext i
  by_cases h : i.val < 14
  · have a : i.val < 28 := by omega
    simp [twoStores,h,a]
  · by_cases a : i.val < 28 <;> simp [twoStores,h,a,emptyStore]

private theorem windowBranch_runs (s : Store 12)
    (old : PathInstance) (path : old.ValidPath) (unit : old.UnitFree)
    (v : Fin old.n) (right : Bool) (b : s 0 = (bagTable (numericBags old)).reverse)
    (id : s 3 = marks v.val) (out : s 6 = []) :
    let H := hostsFromOldBags (oldEdges old) (oldBagsOf old) (oldBagsOf_cover old path)
      (oldEdges_loopless old unit)
    ∃ t ≤ oldWindowCarryCost (numericBags old) v.val old.n,
      (windowBranch right).Run (twoStores s (emptyStore 68)) t
        (twoStores (put s 6 (marks (if right then (H.last v).val else (H.first v).val)))
          (emptyStore 68)) := by
  dsimp only
  obtain ⟨t,ht,R⟩ := oldWindowCarry_runs s 0 3 6 old path unit v right b id
  rw [out,List.append_nil] at R
  have L := lift_first_run (emptyStore 38) R
  rw [extendWindow,extendWindow] at L
  exact ⟨t,ht,L⟩

private theorem compareBranch_runs (s : Store 12) (d M : Nat)
    (rd : s 5 = marks d) (rm : s 4 = marks M) (out : s 8 = []) :
    ∃ t ≤ lessBudget d M,
      compareBranch.Run (twoStores s (emptyStore 68)) t
        (twoStores (put s 8 [decide (d<M)]) (emptyStore 68)) := by
  obtain ⟨t,ht,R⟩ := lessAfter_runs s 5 4 8 d M rd rm
  rw [out] at R
  have X := lift_first_run (emptyStore 54) R
  rw [extendComparison,extendComparison] at X
  exact ⟨t,ht,X⟩

private theorem pushOffset_runs (s : Store 12) (src : Bank 12) (n : Nat)
    (rd : s src = marks n) (out : s 7 = []) (blank : s 9 = [])
    (h₁ : src ≠ 7) (h₂ : src ≠ 9) :
    (pushOffset src).Run (twoStores s (emptyStore 68)) (6*n+4)
      (twoStores (put s 7 (marks (n+1))) (emptyStore 68)) := by
  have A := copyForward_runs src 7 9 h₁ h₂ (by decide) s blank
  rw [rd,marks_len,out,List.append_nil] at A
  let q := put s 7 (marks n)
  have B := changeOne_run (7 : Bank 12) (.push true) q
  rw [show q 7 = marks n from put_here ..,
    show StackOp.apply (.push true) (marks n) = marks (n+1) from rfl,
    show put q 7 (marks (n+1)) = put s 7 (marks (n+1)) from put_again ..] at B
  have R := lift_first_run (emptyStore 68) (Block.seq_run A B)
  simpa only [Nat.add_assoc] using R

private theorem placeFlag (s : Store 12) (b : Bool) :
    yesAt (clockLeft 8) (tops (twoStores (put s 8 [b]) (emptyStore 68))) = b := by
  change ((twoStores (put s 8 [b]) (emptyStore 68) (clockLeft 8)).head? == some true) = b
  rw [twoStores_left,put_here]
  cases b <;> rfl

private theorem clearFlag_runs (s : Store 12) (a o : Nat) (b : Bool) (blank : s 8 = []) :
    (liftBlock clockLeft (clear 8)).Run
      (twoStores (put (put (put s 8 [b]) 6 (marks a)) 7 (marks o)) (emptyStore 68)) 4
      (twoStores (put (put s 6 (marks a)) 7 (marks o)) (emptyStore 68)) := by
  let q := put (put (put s 8 [b]) 6 (marks a)) 7 (marks o)
  have ones : q 8 = [b] :=
    (put_other _ (by decide) _).trans ((put_other _ (by decide) _).trans (put_here ..))
  have E := clear_run (8 : Bank 12) q
  have restore : put q 8 [] = put (put s 6 (marks a)) 7 (marks o) := by
    dsimp only [q]
    rw [put_commute _ 7 8 _ _ (by decide),put_commute _ 6 8 _ _ (by decide),put_again,
      ← blank,put_same]
  rw [ones,restore] at E
  exact lift_first_run (emptyStore 68) E

theorem indexedHostCarryCost_bounded (bs : List (List Nat)) (W i M u v N : Nat)
    (index : i ≤ M) (ux : u ≤ N) (vx : v ≤ N) :
    indexedHostCarryCost bs W i u v N ≤ indexedHostCarryCost bs W M N N N := by
  have grow := Nat.mul_le_mul_left (36*N+170) index
  unfold indexedHostCarryCost indexedHostCost indexedEdgeCost pairHostCost vectorCost
  omega

def selectClockBudget (bs : List (List Nat)) (W N v D M : Nat) : Nat :=
  oldWindowCarryCost bs v N+indexedHostCarryCost bs W M N N N+
    lessBudget D M+6*(D+M)+12

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2600000 in
/-- Exact physical three-way site selection with a live deadline and oracle-free
lookup for the old edge host. In particular the sentinel is determined by
comparing real counters. No site, host or offset is provided as a numeric
input to this block. -/
theorem selectClockSite_runs (s : Store 12) (old : PathInstance) (path : old.ValidPath)
    (unit : old.UnitFree) {L S Δ : Nat} (hS : 2≤S)
    (fit : ∀ v, degree (oldSorted old path) v ≤ Δ) (size : L+1=block S Δ)
    (v : Fin old.n) (j : Fin (L+1))
    (bags : s 0 = (bagTable (numericBags old)).reverse)
    (edges : s 1 = (positiveRowsWire (scheduledEdges old path)).reverse)
    (rj : s 2 = marks j.val) (rv : s 3 = marks v.val)
    (rM : s 4 = marks (oldSorted old path).length)
    (rD : s 5 = marks (deadline hS fit size v j))
    (h6 : s 6 = []) (h7 : s 7 = []) (h8 : s 8 = []) (h9 : s 9 = []) :
    let H := hostsFromOldBags (oldEdges old) (oldBagsOf old) (oldBagsOf_cover old path)
      (oldEdges_loopless old unit)
    let site := clockSite hS fit size H v j
    ∃ t ≤ selectClockBudget (numericBags old) (positiveRowsWire (scheduledEdges old path)).length
        old.n v.val (deadline hS fit size v j) (oldSorted old path).length,
      selectClockSite.Run (twoStores s (emptyStore 68)) t
        (twoStores (put (put s 6 (marks site.1)) 7 (marks site.2)) (emptyStore 68)) := by
  dsimp only
  let H := hostsFromOldBags (oldEdges old) (oldBagsOf old) (oldBagsOf_cover old path)
    (oldEdges_loopless old unit)
  let E := oldSorted old path
  let D := deadline hS fit size v j
  let β := selectClockBudget (numericBags old) (positiveRowsWire (scheduledEdges old path)).length
    old.n v.val D E.length
  change ∃ t ≤ β, selectClockSite.Run _ t
    (twoStores (put (put s 6 (marks (clockSite hS fit size H v j).1))
      7 (marks (clockSite hS fit size H v j).2)) (emptyStore 68))
  have localTop : twoStores s (emptyStore 68) (clockLeft 2) = marks j.val :=
    (twoStores_left ..).trans rj
  by_cases zero : j.val=0
  · obtain ⟨t,ht,A⟩ := windowBranch_runs s old path unit v false bags rv h6
    have off : nonempty (clockLeft 2) (tops (twoStores s (emptyStore 68))) = false := by
      rw [read_nonempty,localTop,zero]; rfl
    have bnd : t+1 ≤ β := by
      dsimp only [β,selectClockBudget]
      omega
    have R := Block.test_no (yes:=selectNonzero) off A
    have e : put (put s 6 (marks (H.first v).val)) 7 (marks 0) = put s 6 (marks (H.first v).val) := by
      rw [show marks 0 = [] by rfl,← h7,← show put s 6 (marks (H.first v).val) 7 = s 7
        from put_other _ (by decide) _,put_same]
    refine ⟨t+1,bnd,?_⟩
    simpa only [clockSite,if_pos zero,e] using R
  · have nonzero : nonempty (clockLeft 2) (tops (twoStores s (emptyStore 68))) = true := by
      rw [read_nonempty,localTop]
      obtain ⟨m,h⟩ := Nat.exists_eq_succ_of_ne_zero zero
      rw [h]
      rfl
    obtain ⟨t,ht,A⟩ := compareBranch_runs s D E.length rD rM h8
    let flag := decide (D<E.length)
    let base := put s 8 [flag]
    have test : yesAt (clockLeft 8) (tops (twoStores base (emptyStore 68))) = flag := placeFlag s flag
    have bro : base 0 = (bagTable (numericBags old)).reverse := (put_other _ (by decide) _).trans bags
    have er : base 1 = (positiveRowsWire (scheduledEdges old path)).reverse :=
      (put_other _ (by decide) _).trans edges
    have vert : base 3 = marks v.val := (put_other _ (by decide) _).trans rv
    have edgecount : base 4 = marks E.length := (put_other _ (by decide) _).trans rM
    have ddl : base 5 = marks D := (put_other _ (by decide) _).trans rD
    have clean : base 6 = [] := (put_other _ (by decide) _).trans h6
    by_cases mid : D<E.length
    · let i : Fin E.length := ⟨D,mid⟩
      let a := (H.host i).val
      let w := put base 6 (marks a)
      obtain ⟨u,hu,B⟩ := indexedHostCarry_runs base 1 0 5 6 old path unit i old.n er bro ddl le_rfl
      rw [clean,List.append_nil] at B
      have C := pushOffset_runs w 5 D ((put_other _ (by decide) _).trans ddl)
        ((put_other _ (by decide) _).trans ((put_other _ (by decide) _).trans h7))
        ((put_other _ (by decide) _).trans ((put_other _ (by decide) _).trans h9))
        (by decide) (by decide)
      have gate : yesAt (clockLeft 8) (tops (twoStores base (emptyStore 68))) = true :=
        test.trans (decide_eq_true mid)
      have Q := Block.test_yes (no:=exitBranch) gate (Block.seq_run B C)
      have R := Block.test_yes (no:=windowBranch false) nonzero (Block.seq_run A (Block.seq_run Q (clearFlag_runs s a (D+1) flag h8)))
      have cost := hu.trans (indexedHostCarryCost_bounded (numericBags old)
        (positiveRowsWire (scheduledEdges old path)).length D E.length
        E[i].1.val E[i].2.val old.n mid.le E[i].1.isLt.le E[i].2.isLt.le)
      have now : clockSite hS fit size H v j = (a,D+1) := by
        unfold clockSite
        change (if j.val=0 then _ else if h : D<E.length then _ else _) = _
        rw [if_neg zero,dif_pos mid]
      refine ⟨t+(u+(6*D+4)+1+4)+1,?_,?_⟩
      · dsimp only [β,selectClockBudget]
        omega
      · rw [now]
        exact R
    · let a := (H.last v).val
      let w := put base 6 (marks a)
      obtain ⟨u,hu,B⟩ := windowBranch_runs base old path unit v true bro vert clean
      have C := pushOffset_runs w 4 E.length ((put_other _ (by decide) _).trans edgecount)
        ((put_other _ (by decide) _).trans ((put_other _ (by decide) _).trans h7))
        ((put_other _ (by decide) _).trans ((put_other _ (by decide) _).trans h9))
        (by decide) (by decide)
      have gate : yesAt (clockLeft 8) (tops (twoStores base (emptyStore 68))) = false :=
        test.trans (decide_eq_false mid)
      have Q := Block.test_no (yes:=middleBranch) gate (Block.seq_run B C)
      have R := Block.test_yes (no:=windowBranch false) nonzero
        (Block.seq_run A (Block.seq_run Q (clearFlag_runs s a (E.length+1) flag h8)))
      have now : clockSite hS fit size H v j = (a,E.length+1) := by
        unfold clockSite
        change (if j.val=0 then _ else if h : D<E.length then _ else _) = _
        rw [if_neg zero,dif_neg mid]
      refine ⟨t+(u+(6*E.length+4)+1+4)+1,?_,?_⟩
      · dsimp only [β,selectClockBudget]
        omega
      · rw [now]
        exact R

#print axioms selectClockSite_runs
end WidthPaper.ReductionComplete.Normalize
