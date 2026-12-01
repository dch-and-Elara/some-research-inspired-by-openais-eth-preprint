import SignedLiveEnter
import SignedCallFrame

set_option autoImplicit false

namespace WidthPaper.ReductionComplete.Normalize

open FinalHard.Blocks StackWire ReadTwo SignedLift

structure ClockBanks (d : Nat) where
  bags : Bank d
  edges : Bank d
  slot : Bank d
  vertex : Bank d
  count : Bank d
  place : Bank d
  micro : Bank d
  blockSize : Bank d
  matching : Bank d

def enterPlan {d : Nat} (r : ClockBanks d) : List (BankPull d 86 9) :=
  [⟨r.bags,0,by decide⟩,⟨r.edges,1,by decide⟩,⟨r.slot,2,by decide⟩,
    ⟨r.vertex,3,by decide⟩,⟨r.count,4,by decide⟩,⟨r.place,10,by decide⟩,
    ⟨r.micro,11,by decide⟩,⟨r.blockSize,14,by decide⟩,⟨r.matching,16,by decide⟩]

def enterClockAfter {d : Nat} (r : ClockBanks d) (output : Bank d) : Block (d+88) :=
  callInstantiated liveEnterTick 13 9 output (enterPlan r)

private def feedClock {d : Nat} (s : Store d) (P : List (BankPull d 86 9)) : Store 86 :=
  pulledStore P s (emptyStore 86)

private def innerClock (q : Store 86) : Store 12 :=
  fun i => q (firstBanks 16 68 (firstBanks 12 2 i))

private def auxClock (q : Store 86) : Store 2 :=
  fun i => q (firstBanks 16 68 (nextBanks 12 2 i))

private theorem feedClock_split {d : Nat} (s : Store d) (P : List (BankPull d 86 9))
    (positions : ∀ f ∈ P, f.dst.val < 18) :
    let q := feedClock s P
    q = twoStores (twoStores (innerClock q) (auxClock q)) (emptyStore 68) := by
  dsimp only
  let q := feedClock s P
  let outer : Store 16 := fun i => q (firstBanks 16 68 i)
  have one : q = twoStores outer (rightStore (d:=16) (k:=68) q) := split_right q outer (by intro i; rfl)
  have two : outer = twoStores (innerClock q) (auxClock q) := @split_right 12 2 outer (innerClock q) (by intro i; rfl)
  have W : rightStore (d:=16) (k:=68) q = emptyStore 68 := by
    funext i
    change pulledStore P s (emptyStore 86) (nextBanks 16 68 i) = []
    apply pulledStore_lookup_none
    intro f h eq
    have b := positions f h
    have e := congrArg (fun i : Bank 86 => i.val) eq
    change 18+i.val=f.dst.val at e
    omega
  calc
    q = twoStores outer (rightStore (d:=16) (k:=68) q) := one
    _ = _ := by rw [two,W]

private theorem enterPlan_input {d : Nat} (r : ClockBanks d) (f : BankPull d 86 9)
    (h : f ∈ enterPlan r) : f.dst.val<18 := by
  simp only [enterPlan,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact (by decide : (0 : Nat)<18)
  · exact (by decide : (1 : Nat)<18)
  · exact (by decide : (2 : Nat)<18)
  · exact (by decide : (3 : Nat)<18)
  · exact (by decide : (4 : Nat)<18)
  · exact (by decide : (10 : Nat)<18)
  · exact (by decide : (11 : Nat)<18)
  · exact (by decide : (14 : Nat)<18)
  · exact (by decide : (16 : Nat)<18)

private theorem enterPlan_regs {d : Nat} (r : ClockBanks d) (s : Store d) :
    let q := feedClock s (enterPlan r)
    let a := innerClock q
    let b := auxClock q
    a 0=s r.bags ∧ a 1=s r.edges ∧ a 2=s r.slot ∧ a 3=s r.vertex ∧ a 4=s r.count ∧
      a 5=[] ∧ a 6=[] ∧ a 7=[] ∧ a 8=[] ∧ a 9=[] ∧ a 10=s r.place ∧ a 11=s r.micro ∧
      a 12=[] ∧ a 13=[] ∧ b 0=s r.blockSize ∧ b 1=[] ∧ b 2=s r.matching := by
  dsimp only
  simp only [feedClock,innerClock,auxClock,enterPlan,pulledStore,List.foldl_cons,List.foldl_nil]
  repeat' constructor
  all_goals first | rfl | exact List.append_nil _

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
/-- Make a reusable isolated clock call on any live input register allocation.
No time value or branch witness is passed to the executable. -/
theorem enterClockAfter_runs {d : Nat} (s : Store d) (r : ClockBanks d) (dst : Bank d)
    (old : PathInstance) (path : old.ValidPath) (unit : old.UnitFree)
    {L S Δ : Nat} (hS : 2≤S) (fit : ∀ v, degree (oldSorted old path) v ≤ Δ)
    (size : L+1=block S Δ) (v : Fin old.n) (j : Fin (L+1))
    (bags : s r.bags = (bagTable (numericBags old)).reverse)
    (edges : s r.edges = (positiveRowsWire (scheduledEdges old path)).reverse)
    (rj : s r.slot = marks j.val) (rv : s r.vertex = marks v.val)
    (rM : s r.count = marks (oldSorted old path).length)
    (w : s r.place = marks ((oldSorted old path).length+2))
    (f : s r.micro = marks (old.n*(L+1)+1)) (rB : s r.blockSize = marks (L+1))
    (matching : s r.matching =
      (numericCNFWire (matchingRows ((oldSorted old path).map bareEdgeIds) (L+1) S)).reverse) :
    let E := oldSorted old path
    let H := hostsFromOldBags (oldEdges old) (oldBagsOf old) (oldBagsOf_cover old path)
      (oldEdges_loopless old unit)
    let U := pullPlanTime (enterPlan r) s+
      liveEnterCost (numericBags old) (positiveRowsWire (scheduledEdges old path)).length
        (s r.matching).length old.n (L+1) v.val j.val (deadline hS fit size v j) E.length old.bags.length
    ∃ t ≤ callBound 86 U,
      (enterClockAfter r dst).Run (twoStores s (emptyStore 86)) t
        (twoStores (put s dst (marks (enterTick hS fit size H v j).val++s dst)) (emptyStore 86)) := by
  dsimp only
  let E := oldSorted old path
  let H := hostsFromOldBags (oldEdges old) (oldBagsOf old) (oldBagsOf_cover old path)
    (oldEdges_loopless old unit)
  let P := enterPlan r
  let q := feedClock s P
  let a := innerClock q
  let b := auxClock q
  have cut : q = twoStores (twoStores a b) (emptyStore 68) := feedClock_split s P (enterPlan_input r)
  obtain ⟨q0,q1,q2,q3,q4,q5,q6,q7,q8,q9,q10,q11,q12,q13,b0,b1,b2⟩ := enterPlan_regs r s
  change a 0=s r.bags at q0
  change a 1=s r.edges at q1
  change a 2=s r.slot at q2
  change a 3=s r.vertex at q3
  change a 4=s r.count at q4
  change b 2=s r.matching at b2
  obtain ⟨t,ht,R⟩ := liveEnterTick_runs a b old path unit hS fit size v j
    (q0.trans bags) (q1.trans edges) (q2.trans rj) (q3.trans rv) (q4.trans rM)
    q5 q6 q7 q8 q9 (q10.trans w) (q11.trans f) q12 (b0.trans rB) b1 (b2.trans matching)
  try dsimp only at ht R
  rw [b2] at ht
  let U := pullPlanTime P s+
    liveEnterCost (numericBags old) (positiveRowsWire (scheduledEdges old path)).length
      (s r.matching).length old.n (L+1) v.val j.val (deadline hS fit size v j) E.length old.bags.length
  have cap : pullPlanTime P s+t ≤ U := Nat.add_le_add_left ht _
  rw [← cut] at R
  let low := v.val*(L+1)+j.val
  let high := (v.val+1)*(L+1)
  let site := clockSite hS fit size H v j
  let tag := marks (enterTick hS fit size H v j).val
  let a' := put (put (put (put (put a 12 (marks low)) 5 (marks (deadline hS fit size v j)))
    6 (marks site.1)) 7 (marks site.2)) 13 (tag++a 13)
  let b' := put b 1 (marks high)
  let z := twoStores (twoStores a' b') (emptyStore 68)
  have PRun : liveEnterTick.Run q t z := R
  have blank : z 9 = [] := by
    change z (firstBanks 16 68 (firstBanks 12 2 9)) = []
    simp only [z,twoStores_left,a']
    exact (put_other _ (by decide) _).trans ((put_other _ (by decide) _).trans
      ((put_other _ (by decide) _).trans ((put_other _ (by decide) _).trans
        ((put_other _ (by decide) _).trans q9))))
  have ans : z 13 = tag := by
    change z (firstBanks 16 68 (firstBanks 12 2 13)) = tag
    simp only [z,twoStores_left,a',put_here,(show a 13=[] from q13),List.append_nil]
  obtain ⟨u,hu,T⟩ := callInstantiated_runs liveEnterTick 13 9 dst P s z t U
    (by decide) blank PRun cap
  rw [ans] at T
  exact ⟨u,hu,T⟩

#print axioms enterClockAfter_runs
end WidthPaper.ReductionComplete.Normalize
