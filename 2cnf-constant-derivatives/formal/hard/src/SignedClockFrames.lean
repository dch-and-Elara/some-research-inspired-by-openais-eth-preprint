import SignedIndexedHost
import SignedCopyBounds

set_option autoImplicit false

namespace WidthPaper.ReductionComplete.Normalize

open FinalHard.Blocks StackWire ReadTwo SignedLift

open private WidthPaper.ReductionComplete.Normalize.vectorAfter_runs
  WidthPaper.ReductionComplete.Normalize.vectorTape_read from SignedHostAfter
open private WidthPaper.ReductionComplete.Normalize.windowStage_runs from SignedOldWindowAfter

private def oldWindowOrdinal (right : Bool) : Bank 28 := if right then 21 else 20

def oldWindowCarry {d : Nat} (bags vertex dst : Bank d) (right : Bool) : Block (d+30) :=
  (oldWindowAfter bags vertex).seq (extractScratch (k:=28) (oldWindowOrdinal right) 25 dst)

def oldWindowCarryCost (bags : List (List Nat)) (v M : Nat) : Nat :=
  97*oldWindowCost bags v M+33

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2300000 in
/-- Return the requested original bag boundary to the enclosing live store and
erase the workspace, so subsequent iterations can use the same physical banks. -/
theorem oldWindowCarry_runs {d : Nat} (s : Store d) (bags vertex dst : Bank d)
    (old : PathInstance) (path : old.ValidPath) (unit : old.UnitFree) (v : Fin old.n) (right : Bool)
    (table : s bags = (bagTable (numericBags old)).reverse) (input : s vertex = marks v.val) :
    let H := hostsFromOldBags (oldEdges old) (oldBagsOf old) (oldBagsOf_cover old path)
      (oldEdges_loopless old unit)
    ∃ t ≤ oldWindowCarryCost (numericBags old) v.val old.n,
      (oldWindowCarry bags vertex dst right).Run (twoStores s (emptyStore 28)) t
        (twoStores (put s dst (marks (if right then (H.last v).val else (H.first v).val)++s dst))
          (emptyStore 28)) := by
  dsimp only
  let bs := numericBags old
  let H := hostsFromOldBags (oldEdges old) (oldBagsOf old) (oldBagsOf_cover old path)
    (oldEdges_loopless old unit)
  let xs := bs.map fun b => decide (v.val ∈ b)
  let p := hostVectorStore [] v.val xs.reverse
  let q : Store (d+16) := twoStores s p
  obtain ⟨u,hu,A⟩ := WidthPaper.ReductionComplete.Normalize.vectorAfter_runs s bags vertex bs
    v.val old.n table input (numericBags_fit old old.n le_rfl)
  have bit : q (vectorTape d) = xs.reverse :=
    (@twoStores_right d 14 s p (nextBanks 12 0 0)).trans
      (WidthPaper.ReductionComplete.Normalize.vectorTape_read v.val xs.reverse)
  obtain ⟨m,hm,B⟩ := WidthPaper.ReductionComplete.Normalize.windowStage_runs q (vectorTape d) xs bit
  have corr := scanWindow_old_exact old path unit v
  change scanWindow none 0 xs = _ at corr
  rw [corr] at B
  have len : xs.length = bs.length := List.length_map _
  rw [len] at hm
  let tail := windowRegs [] xs.length (some ((H.first v).val,(H.last v).val))
  let full : Store (d+30) := @twoStores (d+16) 12 q tail
  let z := rightStore (d:=d) (k:=28) full
  have frame : full = twoStores s z := by
    apply split_right
    intro i
    change full (firstBanks (d+16) 12 (firstBanks d 14 i)) = s i
    exact (twoStores_left ..).trans (twoStores_left ..)
  have init : @twoStores (d+16) 12 (twoStores s (emptyStore 14)) (emptyStore 12) =
      twoStores s (emptyStore 28) := by
    funext i
    by_cases h : i.val < d+2
    · have a : i.val < d+16+2 := by omega
      simp [twoStores,h,a]
    · by_cases a : i.val < d+16+2 <;> simp [twoStores,h,a,emptyStore]
  have C : (oldWindowAfter bags vertex).Run
      (@twoStores (d+16) 12 (twoStores s (emptyStore 14)) (emptyStore 12)) (u+m) full :=
    Block.seq_run (lift_first_run (emptyStore 12) A) B
  rw [init,frame] at C
  let U := oldWindowCost bs v.val old.n
  have enough : u+m ≤ U := by
    change u+m ≤ vectorCost bs v.val old.n+9*bs.length+3+(15*bs.length+15)*bs.length+1
    omega
  have hZ : boundedStore z U := fun i => (right_growth C i).trans enough
  have scratch : z 25 = [] :=
    (@twoStores_right (d+16) 12 q tail 9).trans rfl
  have ret : z (oldWindowOrdinal right) =
      marks (if right then (H.last v).val else (H.first v).val) := by
    cases right
    · exact (@twoStores_right (d+16) 12 q tail 4).trans rfl
    · exact (@twoStores_right (d+16) 12 q tail 5).trans rfl
  obtain ⟨t,ht,D⟩ := extractScratch_runs (oldWindowOrdinal right) 25 dst
    (by cases right <;> decide) s z scratch U hZ
  rw [ret] at D
  exact ⟨u+m+t, by change _ ≤ 97*U+33; omega, Block.seq_run C D⟩

private def indexedHostHead {d : Nat} (edges bags pos : Bank d) : Block (d+70) :=
  liftBlock (firstBanks (d+68) 0) (indexedHostAfter edges bags pos)

def indexedHostCarry {d : Nat} (edges bags pos dst : Bank d) : Block (d+70) :=
  (indexedHostHead edges bags pos).seq (extractScratch (k:=68) 57 68 dst)

def indexedHostCarryCost (bags : List (List Nat)) (w i u v U : Nat) : Nat :=
  217*indexedHostCost bags w i u v U+73

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2300000 in
theorem indexedHostCarry_runs {d : Nat} (s : Store d) (edges bags pos dst : Bank d)
    (old : PathInstance) (path : old.ValidPath) (unit : old.UnitFree)
    (i : Fin (oldSorted old path).length) (U : Nat)
    (raw : s edges = (positiveRowsWire (scheduledEdges old path)).reverse)
    (table : s bags = (bagTable (numericBags old)).reverse) (cursor : s pos = marks i.val)
    (cap : old.n ≤ U) :
    let e := (oldSorted old path)[i]
    let H := hostsFromOldBags (oldEdges old) (oldBagsOf old) (oldBagsOf_cover old path)
      (oldEdges_loopless old unit)
    ∃ t ≤ indexedHostCarryCost (numericBags old) (positiveRowsWire (scheduledEdges old path)).length
        i.val e.1.val e.2.val U,
      (indexedHostCarry edges bags pos dst).Run (twoStores s (emptyStore 68)) t
        (twoStores (put s dst (marks (H.host i).val++s dst)) (emptyStore 68)) := by
  dsimp only
  let e := (oldSorted old path)[i]
  let H := hostsFromOldBags (oldEdges old) (oldBagsOf old) (oldBagsOf_cover old path)
    (oldEdges_loopless old unit)
  obtain ⟨u,hu,q,A,ret,keep⟩ := indexedHostAfter_runs s edges bags pos old path unit i U raw table cursor cap
  let full : Store (d+70) := @twoStores (d+68) 0 q (emptyStore 0)
  let z := rightStore (d:=d) (k:=68) full
  have frame : full = twoStores s z := by
    apply split_right
    intro j
    change full (firstBanks (d+68) 0 (firstBanks d 66 j)) = s j
    exact (twoStores_left ..).trans (keep j)
  have init : @twoStores (d+68) 0 (twoStores s (emptyStore 66)) (emptyStore 0) =
      twoStores s (emptyStore 68) := by
    funext j
    by_cases h : j.val < d+2
    · have a : j.val < d+68+2 := by omega
      simp [twoStores,h,a]
    · by_cases a : j.val < d+68+2 <;> simp [twoStores,h,a,emptyStore]
  have C : (indexedHostHead edges bags pos).Run
      (@twoStores (d+68) 0 (twoStores s (emptyStore 66)) (emptyStore 0)) u full :=
    lift_first_run (emptyStore 0) A
  rw [init,frame] at C
  let K := indexedHostCost (numericBags old) (positiveRowsWire (scheduledEdges old path)).length
    i.val e.1.val e.2.val U
  have hu' : u ≤ K := hu
  have bounded : boundedStore z K := fun j => (right_growth C j).trans hu'
  have scratch : z 68 = [] := @twoStores_right (d+68) 0 q (emptyStore 0) 0
  have read : z 57 = marks (H.host i).val :=
    (@twoStores_left (d+68) 0 q (emptyStore 0) (indexedHostResult d)).trans ret
  obtain ⟨t,ht,B⟩ := extractScratch_runs (k:=68) 57 68 dst (by decide) s z scratch K bounded
  rw [read] at B
  exact ⟨u+t,by change _ ≤ 217*K+73; omega,Block.seq_run C B⟩

#print axioms oldWindowCarry_runs
#print axioms indexedHostCarry_runs
end WidthPaper.ReductionComplete.Normalize
