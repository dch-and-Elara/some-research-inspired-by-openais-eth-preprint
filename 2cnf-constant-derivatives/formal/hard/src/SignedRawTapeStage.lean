import SignedTapeCaller
import SignedClauseWriter

set_option autoImplicit false

namespace WidthPaper.ReductionComplete.Normalize

open FinalHard.Blocks StackWire ReadTwo SignedLift CNFLayout

def rawNativeTapeBanks (z : Bool) : NativeTapeBanks (rawClauseWork z) where
  bags := rawClauseOuter z (rawMatchOuter z (rawOrderOuter z (rawBagsRead z)))
  edges := rawClauseOuter z (rawMatchOuter z (rawSortedRead z))
  matching := rawClauseOuter z (rawMatchOut z)
  copies := rawClauseOuter z (rawMatchOuter z (rawOrderOuter z (rawCopiesRead z)))
  all := rawClauseOuter z (rawMatchOuter z (rawOrderOuter z (rawVerticesRead z)))

def rawNativeTapeStage (z : Bool) : Block (rawClauseWork z+120) :=
  produceNativeTapeStage (rawNativeTapeBanks z)

def oldScheduleNonempty (old : PathInstance) (p : old.ValidPath) (none : old.clauses ≠ []) :
    oldSorted old p ≠ [] :=
  ordered_nonempty (oldEdges old) (oldBagsOf old) (oldBagsOf_cover old p) (oldEdges_nonempty old none)

abbrev nativeCopiesEquiv (old : PathInstance) (p : old.ValidPath) (nonempty : old.clauses ≠ []) (g : Nat) :=
  fixed_block (max 3 g) (oldScheduleNonempty old p nonempty)

def rawNativeWitness (old : PathInstance) (p : old.ValidPath) (unit : old.UnitFree)
    (nonempty : old.clauses ≠ []) (g : Nat) :=
  TapeCostWitness old p unit (fixedStride_min (max 3 g)) (degree_le_max (oldSorted old p))
    (nativeCopiesEquiv old p nonempty g)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1600000 in
/-- Concrete retainer: the original full clause run already gave all five
source banks. The stage reads them directly, with no hypothetical
supplied interval, event list, count, or bag decomposition. -/
theorem rawNativeTapeStage_runs (z : Bool) (g : Nat) (s : Store (rawClauseWork z))
    (old : PathInstance) (p : old.ValidPath) (unit : old.UnitFree) (nonempty : old.clauses ≠ [])
    (U : Nat) (Ncap : old.n ≤ U)
    (bags : s (rawNativeTapeBanks z).bags=(bagTable (numericBags old)).reverse)
    (edges : s (rawNativeTapeBanks z).edges=(positiveRowsWire (scheduledEdges old p)).reverse)
    (matching : s (rawNativeTapeBanks z).matching =
      (numericCNFWire (matchingRows (scheduledEdges old p) (signedCopies old p g) (fixedStride (max 3 g)))).reverse)
    (copies : s (rawNativeTapeBanks z).copies=marks (signedCopies old p g))
    (all : s (rawNativeTapeBanks z).all=marks (old.n*(signedCopies old p g)))
    (caps : rawNativeWitness old p unit nonempty g) :
    let E := oldSorted old p
    let L := cycleLast (max 3 g) E
    let S := fixedStride (max 3 g)
    let Δ := maxDegree E
    let T := old.bags.length
    let H := compactHosts old p unit
    let W := timedWalk (fixedStride_min (max 3 g)) (degree_le_max E) (nativeCopiesEquiv old p nonempty g) H
    let edge := edgeTick (L:=L) (s:=S) (Δ:=Δ) H
    let horizon := T*(E.length+2)*(old.n*(L+1)+1)
    ∃ t ≤ pullPlanTime (nativeTapePlan (rawNativeTapeBanks z)) s+
        (compactDimensionsCost (numericBags old) (positiveRowsWire (scheduledEdges old p)).length
          E.length (old.n*(L+1)) T old.n U + ((caps.group+1)*old.n+1)+((caps.edge+5)*E.length+1)),
      ∃ w : Store 118,
      (rawNativeTapeStage z).Run (twoStores s (emptyStore 118)) t (twoStores s w) ∧
      w 20=(intervalTable (scheduleIntervals W)).reverse ∧
      w 21=(vertexRecords (scheduleEndpoints W edge)).reverse ∧
      w 22=marks (scheduleEndpoints W edge).length ∧ w 10=marks horizon := by
  dsimp only
  let E := oldSorted old p
  let L := cycleLast (max 3 g) E
  let S := fixedStride (max 3 g)
  let Δ := maxDegree E
  let HS := fixedStride_min (max 3 g)
  let HF := degree_le_max E
  let HN := nativeCopiesEquiv old p nonempty g
  have eq : L+1=signedCopies old p g := HN
  have ma : s (rawNativeTapeBanks z).matching =
      (numericCNFWire (matchingRows (E.map bareEdgeIds) (L+1) S)).reverse :=
    matching.trans (congrArg (fun a => (numericCNFWire (matchingRows (scheduledEdges old p) a S)).reverse) eq.symm)
  have cp : s (rawNativeTapeBanks z).copies=marks (L+1) := copies.trans (congrArg marks eq.symm)
  have nb : s (rawNativeTapeBanks z).all=marks (old.n*(L+1)) :=
    all.trans (congrArg (fun a => marks (old.n*a)) eq.symm)
  exact @produceNativeTapeStage_runs (rawClauseWork z) s (rawNativeTapeBanks z) old p unit L S Δ
    HS HF HN U Ncap bags edges ma cp nb caps

#print axioms rawNativeTapeStage_runs
end WidthPaper.ReductionComplete.Normalize
