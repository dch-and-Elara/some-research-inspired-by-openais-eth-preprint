import SignedHostBagScan
import SignedMachineScope

set_option autoImplicit false

namespace WidthPaper.ReductionComplete.Normalize

open FinalHard.Blocks StackWire ReadTwo

private def loadEventMember {d : Nat} (tape count tick : Bank d) : Block (d+14) :=
  (pullBackward tape (0 : Bank 12) 3 9).seq
    (pullPlan 9 [⟨count,1,by decide⟩,⟨tick,4,by decide⟩])

def eventMemberAfter {d : Nat} (tape count tick out : Bank d) : Block (d+14) :=
  ((loadEventMember tape count tick).seq (liftBlock (nextBanks d 12) memberScan)).seq
    (extractScratch (k:=12) 8 9 out)

def eventMemberBudget (bytes count tick U : Nat) : Nat :=
  49*(9*bytes+3+(6*(count+tick)+5)+((9*U+42)*count+1))+17

private theorem loadEventMember_runs {d : Nat} (s : Store d) (tape count tick : Bank d)
    (w : Word) (n τ : Nat) (raw : s tape=w.reverse) (nread : s count=marks n) (tread : s tick=marks τ) :
    (loadEventMember tape count tick).Run (twoStores s (emptyStore 12))
      (9*w.length+3+(6*(n+τ)+5)) (twoStores s (bagMemberStore w n τ false)) := by
  let P : List (BankPull d 12 9) := [⟨count,1,by decide⟩,⟨tick,4,by decide⟩]
  have A := pullBackward_runs tape (0 : Bank 12) 3 9 (by decide) (by decide) s (emptyStore 12) rfl rfl
  rw [raw,List.length_reverse,List.reverse_reverse,show emptyStore 12 0=[] from rfl,List.append_nil] at A
  let p := put (emptyStore 12) 0 w
  have B := pullPlan_runs (9 : Bank 12) P s p rfl
  have fmt : pulledStore P s p=bagMemberStore w n τ false := by
    simp only [P,pulledStore,List.foldl_cons,List.foldl_nil,nread,tread]
    rw [show p 1=[] from rfl,List.append_nil,show put p 1 (marks n) 4=[] from rfl,List.append_nil]
    funext j; fin_cases j <;> rfl
  have time : pullPlanTime P s=6*(n+τ)+5 := by
    simp only [P,pullPlanTime,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,nread,tread,marks_len]
    omega
  rw [fmt,time] at B
  exact Block.seq_run A B

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2200000 in
/-- Physically recognize a tick in the emitted event tape. Duplicated
events count as one match, not as repeated retained snapshots. -/
theorem eventMemberAfter_runs {d : Nat} (s : Store d) (tape count tick out : Bank d)
    (xs : List Nat) (τ U : Nat) (raw : s tape=(vertexRecords xs).reverse)
    (nread : s count=marks xs.length) (tread : s tick=marks τ)
    (fit : ∀ x ∈ xs, x ≤ U) :
    ∃ t ≤ eventMemberBudget (vertexRecords xs).length xs.length τ U,
      (eventMemberAfter tape count tick out).Run (twoStores s (emptyStore 12)) t
        (twoStores (put s out (marks (decide (τ∈xs)).toNat++s out)) (emptyStore 12)) := by
  let w := vertexRecords xs
  let b := decide (τ∈xs)
  let p := bagMemberStore [] 0 τ b
  have A := loadEventMember_runs s tape count tick w xs.length τ raw nread tread
  obtain ⟨v,hv,B⟩ := memberScan_runs xs [] τ U false fit
  rw [List.append_nil,Bool.false_or] at B
  have C := Block.seq_run A (lift_next_run s B)
  let t₀ := 9*w.length+3+(6*(xs.length+τ)+5)+v
  let K := 9*w.length+3+(6*(xs.length+τ)+5)+((9*U+42)*xs.length+1)
  have lim : t₀≤K := by dsimp only [t₀,K]; omega
  have size : boundedStore p K := fun i => (right_growth C i).trans lim
  obtain ⟨t,ht,R⟩ := extractScratch_runs 8 9 out (by decide) s p rfl K size
  rw [show p 8=marks b.toNat from rfl] at R
  exact ⟨t₀+t,by change _ ≤ 49*K+17; omega,Block.seq_run C R⟩

#print axioms eventMemberAfter_runs
end WidthPaper.ReductionComplete.Normalize
