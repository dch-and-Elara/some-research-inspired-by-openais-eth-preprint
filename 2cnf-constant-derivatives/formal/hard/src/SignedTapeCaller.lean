import SignedNativeTapes

set_option autoImplicit false

namespace WidthPaper.ReductionComplete.Normalize

open FinalHard.Blocks StackWire ReadTwo SignedLift CNFLayout

structure NativeTapeBanks (d : Nat) where
  bags : Bank d
  edges : Bank d
  matching : Bank d
  copies : Bank d
  all : Bank d

def nativeTapePlan {d : Nat} (banks : NativeTapeBanks d) : List (BankPull d 118 9) :=
  [⟨banks.bags,0,by decide⟩,⟨banks.edges,1,by decide⟩,⟨banks.matching,2,by decide⟩,
   ⟨banks.copies,3,by decide⟩,⟨banks.all,4,by decide⟩]

def produceNativeTapeStage {d : Nat} (banks : NativeTapeBanks d) : Block (d+120) :=
  (pullPlan 9 (nativeTapePlan banks)).seq (liftBlock (nextBanks d 118) nativeTapes)

private theorem seed_only {d : Nat} (banks : NativeTapeBanks d) (s : Store d) (i : Bank 118) (hi : 4 < i.val) :
    pulledStore (nativeTapePlan banks) s (emptyStore 118) i=[] := by
  apply pulledStore_lookup_none
  intro f h e
  have z := congrArg (fun n : Bank 118 => n.val) e
  simp only [nativeTapePlan,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl
  · change i.val=0 at z; omega
  · change i.val=1 at z; omega
  · change i.val=2 at z; omega
  · change i.val=3 at z; omega
  · change i.val=4 at z; omega

private theorem seedRegs {d : Nat} (r : NativeTapeBanks d) (s : Store d) :
    let p := pulledStore (nativeTapePlan r) s (emptyStore 118)
    p 0=s r.bags ∧ p 1=s r.edges ∧ p 2=s r.matching ∧ p 3=s r.copies ∧ p 4=s r.all := by
  dsimp only
  simp only [nativeTapePlan,pulledStore,List.foldl_cons,List.foldl_nil]
  refine ⟨?_,?_,?_,?_,?_⟩ <;> exact List.append_nil _

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5200000 in
/-- Outer calling convention: copy real old/wire/count inputs into a
fresh extension, run the complete source emitter and preserve every
bank in the user's original retained frame. -/
theorem produceNativeTapeStage_runs {d : Nat} (s : Store d) (r : NativeTapeBanks d)
    (old : PathInstance) (path : old.ValidPath) (unit : old.UnitFree) {L S Δ : Nat}
    (hS : 2 ≤ S) (fit : ∀ v, degree (oldSorted old path) v ≤ Δ) (size : L+1=block S Δ) (U : Nat) (cap : old.n ≤ U)
    (bags : s r.bags=(bagTable (numericBags old)).reverse)
    (edges : s r.edges=(positiveRowsWire (scheduledEdges old path)).reverse)
    (matching : s r.matching=(numericCNFWire (matchingRows ((oldSorted old path).map bareEdgeIds) (L+1) S)).reverse)
    (copies : s r.copies=marks (L+1)) (all : s r.all=marks (old.n*(L+1)))
    (cost : TapeCostWitness old path unit hS fit size) :
    let E := oldSorted old path
    let T := old.bags.length
    let H := compactHosts old path unit
    let W := timedWalk hS fit size H
    let edge := edgeTick (L:=L) (s:=S) (Δ:=Δ) H
    let horizon := T*(E.length+2)*(old.n*(L+1)+1)
    ∃ t  ≤  pullPlanTime (nativeTapePlan r) s+
        (compactDimensionsCost (numericBags old) (positiveRowsWire (scheduledEdges old path)).length
          E.length (old.n*(L+1)) T old.n U + ((cost.group+1)*old.n+1)+((cost.edge+5)*E.length+1)),
      ∃ w : Store 118,
      (produceNativeTapeStage r).Run (twoStores s (emptyStore 118)) t (twoStores s w) ∧
      w 20=(intervalTable (scheduleIntervals W)).reverse ∧
      w 21=(vertexRecords (scheduleEndpoints W edge)).reverse ∧
      w 22=marks (scheduleEndpoints W edge).length ∧ w 10=marks horizon := by
  dsimp only
  let P := nativeTapePlan r
  let q := pulledStore P s (emptyStore 118)
  let p : Store 30 := fun j => q (firstBanks 30 86 j)
  have h := pullPlan_runs (9 : Bank 118) P s (emptyStore 118) rfl
  have G : q=twoStores p (emptyStore 86) := by
    have sep : q=twoStores p (rightStore (d:=30) (k:=86) q) :=
      @split_right 30 86 q p (fun j => show q (firstBanks 30 86 j)=p j from rfl)
    have off : rightStore (d:=30) (k:=86) q=emptyStore 86 := by
      funext i
      apply seed_only r s (nextBanks 30 86 i)
      change 4<32+i.val
      omega
    exact sep.trans (congrArg (twoStores p) off)
  obtain ⟨a₀,a₁,a₂,a₃,a₄⟩ := seedRegs r s
  have seed : TapeFront p old path L S := by
    refine ⟨a₀.trans bags,a₁.trans edges,a₂.trans matching,a₃.trans copies,a₄.trans all,?_⟩
    intro j hj
    exact seed_only r s (firstBanks 30 86 j) hj
  obtain ⟨t,ht,out,A,v₀,v₁,v₂,v₃⟩ := nativeTapes_runs p old path unit hS fit size seed U cap cost
  rw [← G] at A
  let w := twoStores out (emptyStore 86)
  exact ⟨pullPlanTime P s+t,Nat.add_le_add_left ht _,w,Block.seq_run h (lift_next_run s A),
    (twoStores_left ..).trans v₀,(twoStores_left ..).trans v₁,(twoStores_left ..).trans v₂,(twoStores_left ..).trans v₃⟩

#print axioms produceNativeTapeStage_runs
end WidthPaper.ReductionComplete.Normalize
