import SignedExitCarry
import SignedWriteTapeFields

set_option autoImplicit false

namespace WidthPaper.ReductionComplete.Normalize

open FinalHard.Blocks StackWire ReadTwo SignedLift

private abbrev compactOrig := firstBanks 30 86

/-- Fixed internal allocation. Banks 0--7 are immutable inputs:
old bags, ordered edges, matching, B, N*B, M, M+2, N*B+1.
Banks 11--19 are vertex/global/local cursors and temporary endpoint
registers; 20/21/22 hold reverse interval/event tapes and actual count.
Banks 28/29 hold the edge cursor and fuel. Bank 31 is kept empty. -/
def compactClock (j : Bank 30) : ClockBanks 30 where
  bags := 0
  edges := 1
  slot := j
  vertex := 11
  count := 5
  place := 6
  micro := 7
  blockSize := 3
  matching := 2

def compactHosts (old : PathInstance) (path : old.ValidPath) (unit : old.UnitFree) :=
  hostsFromOldBags (oldEdges old) (oldBagsOf old) (oldBagsOf_cover old path) (oldEdges_loopless old unit)

structure CompactInputs (s : Store 30) (old : PathInstance) (path : old.ValidPath) (L S : Nat) : Prop where
  bags : s 0 = (bagTable (numericBags old)).reverse
  edges : s 1 = (positiveRowsWire (scheduledEdges old path)).reverse
  matching : s 2 = (numericCNFWire (matchingRows ((oldSorted old path).map bareEdgeIds) (L+1) S)).reverse
  size : s 3 = marks (L+1)
  all : s 4 = marks (old.n*(L+1))
  count : s 5 = marks (oldSorted old path).length
  place : s 6 = marks ((oldSorted old path).length+2)
  micro : s 7 = marks (old.n*(L+1)+1)

theorem CompactInputs.keep {s q : Store 30} {old : PathInstance} {path : old.ValidPath} {L S : Nat}
    (x : CompactInputs s old path L S) (r : ∀ i : Bank 30, i.val≤7 → q i=s i) :
    CompactInputs q old path L S :=
  ⟨(r 0 (by decide)).trans x.bags,(r 1 (by decide)).trans x.edges,
    (r 2 (by decide)).trans x.matching,(r 3 (by decide)).trans x.size,(r 4 (by decide)).trans x.all,
    (r 5 (by decide)).trans x.count,(r 6 (by decide)).trans x.place,(r 7 (by decide)).trans x.micro⟩

theorem CompactInputs.put {s : Store 30} {old : PathInstance} {path : old.ValidPath} {L S : Nat}
    (x : CompactInputs s old path L S) (i : Bank 30) (w : Word) (outside : (7 : Nat) < i.val) :
    CompactInputs (put s i w) old path L S := x.keep (fun j small => put_other _ (by
      intro e
      exact (Nat.not_lt_of_ge (show i.val ≤ 7 from e ▸ small)) outside) _)

def placeCompact12 (A : Block 44) : Block 118 := liftBlock (firstBanks 44 72) A
def placeCompact16 (A : Block 48) : Block 118 := liftBlock (firstBanks 48 68) A
def placeCompact26 (A : Block 58) : Block 118 := liftBlock (firstBanks 58 58) A
def placeCompactLocal (A : Block 30) : Block 118 := liftBlock compactOrig A

private theorem compactPad12 (s : Store 30) :
    @twoStores 44 72 (twoStores s (emptyStore 12)) (emptyStore 72) =
      twoStores s (emptyStore 86) := by
  funext j
  by_cases j0 : j.val<32
  · have j1 : j.val<46 := by omega
    simp [twoStores,j0,j1]
  · by_cases j1 : j.val<46 <;> simp [twoStores,j0,j1,emptyStore]

private theorem compactPad16 (s : Store 30) :
    @twoStores 48 68 (twoStores s (emptyStore 16)) (emptyStore 68) =
      twoStores s (emptyStore 86) := by
  funext j
  by_cases j0 : j.val<32
  · have j1 : j.val<50 := by omega
    simp [twoStores,j0,j1]
  · by_cases j1 : j.val<50 <;> simp [twoStores,j0,j1,emptyStore]

private theorem compactPad26 (s : Store 30) :
    @twoStores 58 58 (twoStores s (emptyStore 26)) (emptyStore 58) =
      twoStores s (emptyStore 86) := by
  funext j
  by_cases j0 : j.val<32
  · have j1 : j.val<60 := by omega
    simp [twoStores,j0,j1]
  · by_cases j1 : j.val<60 <;> simp [twoStores,j0,j1,emptyStore]

theorem placeCompact12_runs {A : Block 44} {s q : Store 30} {t : Nat}
    (h : A.Run (twoStores s (emptyStore 12)) t (twoStores q (emptyStore 12))) :
    (placeCompact12 A).Run (twoStores s (emptyStore 86)) t (twoStores q (emptyStore 86)) := by
  have R := lift_first_run (emptyStore 72) h
  rw [compactPad12,compactPad12] at R
  exact R

theorem placeCompact16_runs {A : Block 48} {s q : Store 30} {t : Nat}
    (h : A.Run (twoStores s (emptyStore 16)) t (twoStores q (emptyStore 16))) :
    (placeCompact16 A).Run (twoStores s (emptyStore 86)) t (twoStores q (emptyStore 86)) := by
  have R := lift_first_run (emptyStore 68) h
  rw [compactPad16,compactPad16] at R
  exact R

theorem placeCompact26_runs {A : Block 58} {s q : Store 30} {t : Nat}
    (h : A.Run (twoStores s (emptyStore 26)) t (twoStores q (emptyStore 26))) :
    (placeCompact26 A).Run (twoStores s (emptyStore 86)) t (twoStores q (emptyStore 86)) := by
  have R := lift_first_run (emptyStore 58) h
  rw [compactPad26,compactPad26] at R
  exact R

theorem placeCompactLocal_runs {A : Block 30} {s q : Store 30} {t : Nat}
    (h : A.Run s t q) :
    (placeCompactLocal A).Run (twoStores s (emptyStore 86)) t (twoStores q (emptyStore 86)) :=
  lift_first_run (emptyStore 86) h

def compactEnterBudget (s : Store 30) (slot : Bank 30) (old : PathInstance)
    (path : old.ValidPath) (B v j D : Nat) : Nat :=
  callBound 86 (pullPlanTime (enterPlan (compactClock slot)) s+
    liveEnterCost (numericBags old) (positiveRowsWire (scheduledEdges old path)).length
      (s 2).length old.n B v j D (oldSorted old path).length old.bags.length)

theorem compactEnter_runs (s : Store 30) (slot dst : Bank 30)
    (old : PathInstance) (path : old.ValidPath) (unit : old.UnitFree) {L S Δ : Nat}
    (hS : 2≤S) (fit : ∀ v, degree (oldSorted old path) v≤Δ) (size : L+1=block S Δ)
    (v : Fin old.n) (j : Fin (L+1)) (src : CompactInputs s old path L S)
    (rv : s 11=marks v.val) (rj : s slot=marks j.val) :
    let H := hostsFromOldBags (oldEdges old) (oldBagsOf old) (oldBagsOf_cover old path)
      (oldEdges_loopless old unit)
    ∃ t≤compactEnterBudget s slot old path (L+1) v.val j.val (deadline hS fit size v j),
      (enterClockAfter (compactClock slot) dst).Run (twoStores s (emptyStore 86)) t
        (twoStores (put s dst (marks (enterTick hS fit size H v j).val++s dst)) (emptyStore 86)) :=
  enterClockAfter_runs s (compactClock slot) dst old path unit hS fit size v j
    src.bags src.edges rj rv src.count src.place src.micro src.size src.matching

#print axioms compactEnter_runs
end WidthPaper.ReductionComplete.Normalize
