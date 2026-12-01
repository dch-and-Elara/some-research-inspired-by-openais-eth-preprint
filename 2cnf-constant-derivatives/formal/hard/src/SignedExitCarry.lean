import SignedEnterCarry
import SignedLiveOtherTicks

set_option autoImplicit false

namespace WidthPaper.ReductionComplete.Normalize

open FinalHard.Blocks StackWire ReadTwo SignedLift

open private WidthPaper.ReductionComplete.Normalize.feedClock WidthPaper.ReductionComplete.Normalize.feedClock_split
  WidthPaper.ReductionComplete.Normalize.innerClock WidthPaper.ReductionComplete.Normalize.auxClock from SignedEnterCarry

private def exitPlan {d : Nat} (r : ClockBanks d) (edgeIdx all : Bank d) : List (BankPull d 86 9) :=
  [⟨r.bags,0,by decide⟩,⟨r.edges,1,by decide⟩,⟨r.vertex,3,by decide⟩,
   ⟨r.count,4,by decide⟩,⟨edgeIdx,5,by decide⟩,⟨r.place,10,by decide⟩,
   ⟨r.micro,11,by decide⟩,⟨all,12,by decide⟩]

def exitClockAfter {d : Nat} (closing : Bool) (r : ClockBanks d) (edgeIdx all dst : Bank d) : Block (d+88) :=
  callInstantiated (liftBlock clockEmbedding (if closing then liveClosingTick else liveOldEdgeTick))
    13 9 dst (exitPlan r edgeIdx all)

private theorem exitPlan_input {d : Nat} (r : ClockBanks d) (edgeIdx all : Bank d) (f : BankPull d 86 9)
    (h : f ∈ exitPlan r edgeIdx all) : f.dst.val<18 := by
  simp only [exitPlan,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact (by decide : (0 : Nat)<18)
  · exact (by decide : (1 : Nat)<18)
  · exact (by decide : (3 : Nat)<18)
  · exact (by decide : (4 : Nat)<18)
  · exact (by decide : (5 : Nat)<18)
  · exact (by decide : (10 : Nat)<18)
  · exact (by decide : (11 : Nat)<18)
  · exact (by decide : (12 : Nat)<18)

private theorem exitPlan_regs {d : Nat} (r : ClockBanks d) (edgeIdx all : Bank d) (s : Store d) :
    let q := WidthPaper.ReductionComplete.Normalize.feedClock s (exitPlan r edgeIdx all)
    let a := WidthPaper.ReductionComplete.Normalize.innerClock q
    a 0=s r.bags ∧ a 1=s r.edges ∧ a 3=s r.vertex ∧ a 4=s r.count ∧ a 5=s edgeIdx ∧
      a 6=[] ∧ a 7=[] ∧ a 9=[] ∧ a 10=s r.place ∧ a 11=s r.micro ∧ a 12=s all ∧ a 13=[] := by
  dsimp only
  simp only [WidthPaper.ReductionComplete.Normalize.feedClock,WidthPaper.ReductionComplete.Normalize.innerClock,
    exitPlan,pulledStore,List.foldl_cons,List.foldl_nil]
  repeat' constructor
  all_goals first | rfl | exact List.append_nil _

private theorem transportOut {d : Nat} (s : Store d) (r : ClockBanks d) (idx all dst : Bank d)
    (closing : Bool) (h o tick time U : Nat)
    (bound : time ≤ U)
    (A :
      let a := WidthPaper.ReductionComplete.Normalize.innerClock
        (WidthPaper.ReductionComplete.Normalize.feedClock s (exitPlan r idx all))
      (if closing then liveClosingTick else liveOldEdgeTick).Run (twoStores a (emptyStore 68)) time
        (twoStores (put (put (put a 6 (marks h)) 7 (marks o)) 13 (marks tick++a 13)) (emptyStore 68))) :
    ∃ t ≤ callBound 86 (pullPlanTime (exitPlan r idx all) s+U),
      (exitClockAfter closing r idx all dst).Run (twoStores s (emptyStore 86)) t
        (twoStores (put s dst (marks tick++s dst)) (emptyStore 86)) := by
  dsimp only at A
  let P := exitPlan r idx all
  let q := WidthPaper.ReductionComplete.Normalize.feedClock s P
  let a := WidthPaper.ReductionComplete.Normalize.innerClock q
  let b := WidthPaper.ReductionComplete.Normalize.auxClock q
  let a' := put (put (put a 6 (marks h)) 7 (marks o)) 13 (marks tick++a 13)
  let z := twoStores (twoStores a' b) (emptyStore 68)
  have q9 : a 9=[] := (exitPlan_regs r idx all s).2.2.2.2.2.2.2.1
  have q13 : a 13=[] := (exitPlan_regs r idx all s).2.2.2.2.2.2.2.2.2.2.2
  have cut : q = twoStores (twoStores a b) (emptyStore 68) :=
    WidthPaper.ReductionComplete.Normalize.feedClock_split s P (exitPlan_input r idx all)
  have w := keepClockInputs b A
  rw [← cut] at w
  have clean : z 9=[] := by
    change z (firstBanks 16 68 (firstBanks 12 2 9))=[]
    simp only [z,twoStores_left,a']
    exact (put_other _ (by decide) _).trans
      ((put_other _ (by decide) _).trans ((put_other _ (by decide) _).trans q9))
  have result : z 13=marks tick := by
    change z (firstBanks 16 68 (firstBanks 12 2 13))=marks tick
    simp only [z,twoStores_left,a',put_here,q13,List.append_nil]
  obtain ⟨t,ht,R⟩ := callInstantiated_runs
    (liftBlock clockEmbedding (if closing then liveClosingTick else liveOldEdgeTick))
    13 9 dst P s z time (pullPlanTime P s+U) (by decide) clean w (Nat.add_le_add_left bound _)
  rw [result] at R
  exact ⟨t,ht,R⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
theorem closingClockAfter_runs {d : Nat} (s : Store d) (r : ClockBanks d) (idx all dst : Bank d)
    (old : PathInstance) (path : old.ValidPath) (unit : old.UnitFree) (v : Fin old.n) (L : Nat)
    (bags : s r.bags = (bagTable (numericBags old)).reverse) (rv : s r.vertex = marks v.val)
    (rM : s r.count = marks (oldSorted old path).length)
    (w : s r.place = marks ((oldSorted old path).length+2))
    (f : s r.micro = marks (old.n*(L+1)+1)) (m : s all = marks (old.n*(L+1))) :
    let E := oldSorted old path
    let H := hostsFromOldBags (oldEdges old) (oldBagsOf old) (oldBagsOf_cover old path)
      (oldEdges_loopless old unit)
    let U := old.bags.length+(E.length+2)+(old.n*(L+1)+1)
    ∃ t ≤ callBound 86 (pullPlanTime (exitPlan r idx all) s+
      (oldWindowCarryCost (numericBags old) v.val old.n+6*E.length+4+tickAfterBudget U U U U U)),
      (exitClockAfter true r idx all dst).Run (twoStores s (emptyStore 86)) t
        (twoStores (put s dst (marks (closeTick (L:=L) H v).val++s dst)) (emptyStore 86)) := by
  dsimp only
  let a := WidthPaper.ReductionComplete.Normalize.innerClock
    (WidthPaper.ReductionComplete.Normalize.feedClock s (exitPlan r idx all))
  obtain ⟨a0,_,a3,a4,_,a6,a7,a9,a10,a11,a12,_⟩ := exitPlan_regs r idx all s
  obtain ⟨u,hu,R⟩ := liveClosingTick_runs a old path unit v L (a0.trans bags) (a3.trans rv) (a4.trans rM)
    a6 a7 a9 (a10.trans w) (a11.trans f) (a12.trans m)
  exact transportOut s r idx all dst true _ _ _ u _ hu R

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
theorem oldEdgeClockAfter_runs {d : Nat} (s : Store d) (r : ClockBanks d) (idx all dst : Bank d)
    (old : PathInstance) (path : old.ValidPath) (unit : old.UnitFree) (L S Δ : Nat)
    (i : Fin (oldSorted old path).length)
    (bags : s r.bags = (bagTable (numericBags old)).reverse)
    (edges : s r.edges = (positiveRowsWire (scheduledEdges old path)).reverse) (ri : s idx = marks i.val)
    (w : s r.place = marks ((oldSorted old path).length+2))
    (f : s r.micro = marks (old.n*(L+1)+1)) (m : s all = marks (old.n*(L+1))) :
    let E := oldSorted old path
    let H := hostsFromOldBags (oldEdges old) (oldBagsOf old) (oldBagsOf_cover old path)
      (oldEdges_loopless old unit)
    let U := old.bags.length+(E.length+2)+(old.n*(L+1)+1)
    ∃ t ≤ callBound 86 (pullPlanTime (exitPlan r idx all) s+
      (indexedHostCarryCost (numericBags old) (positiveRowsWire (scheduledEdges old path)).length
        E.length old.n old.n old.n+6*i.val+4+tickAfterBudget U U U U U)),
      (exitClockAfter false r idx all dst).Run (twoStores s (emptyStore 86)) t
        (twoStores (put s dst (marks (edgeTick (L:=L) (s:=S) (Δ:=Δ) H i).val++s dst)) (emptyStore 86)) := by
  dsimp only
  let a := WidthPaper.ReductionComplete.Normalize.innerClock
    (WidthPaper.ReductionComplete.Normalize.feedClock s (exitPlan r idx all))
  obtain ⟨a0,a1,_,_,a5,a6,a7,a9,a10,a11,a12,_⟩ := exitPlan_regs r idx all s
  obtain ⟨u,hu,R⟩ := liveOldEdgeTick_runs a old path unit L S Δ i (a0.trans bags)
    (a1.trans edges) (a5.trans ri) a6 a7 a9 (a10.trans w) (a11.trans f) (a12.trans m)
  exact transportOut s r idx all dst false _ _ _ u _ hu R

#print axioms closingClockAfter_runs
#print axioms oldEdgeClockAfter_runs
end WidthPaper.ReductionComplete.Normalize
