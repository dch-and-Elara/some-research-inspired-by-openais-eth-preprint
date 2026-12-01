import ScheduleTransport

set_option autoImplicit false

namespace WidthPaper.ReductionComplete.Normalize

open FinalHard.Blocks StackWire

abbrev scheduleBank := firstBanks 18 40
abbrev callBank := nextBanks 18 40
abbrev scheduleScratch := scheduleBank 19

def scheduleFrame (s : Store 18) : Store 60 := twoStores s (fun _ : Bank 40 => [])

def send (i : Bank 18) (j : Bank 40) (hi : i ≠ 19) : BankRoute scheduleScratch :=
  ⟨scheduleBank i,callBank j,bank_groups_disjoint _ _,fun h => hi (scheduleBank.injective h),
    (bank_groups_disjoint _ _).symm⟩

def receive (i : Bank 40) (j : Bank 18) (hj : j ≠ 19) : BankRoute scheduleScratch :=
  ⟨callBank i,scheduleBank j,(bank_groups_disjoint _ _).symm,
    (bank_groups_disjoint _ _).symm,fun h => hj (scheduleBank.injective h)⟩

def invokeSchedule (ins outs : List (BankRoute scheduleScratch)) (B : Block 40) : Block 60 :=
  (routeBlock scheduleScratch ins).seq ((liftBlock callBank B).seq
    ((routeBlock scheduleScratch outs).seq (liftBlock callBank blankBanks)))

private theorem routed_bound {k : Nat} {tmp : Bank k} (rs : List (BankRoute tmp))
    (s : Store k) (M : Nat) (h : boundedStore s M) : boundedStore (routeStore rs s) M := by
  induction rs generalizing s with
  | nil => exact h
  | cons r rs ih => exact ih _ (h.put r.dst (s r.src) (h r.src))

def scheduleCallTime (ins outs M T : Nat) : Nat :=
  (9*M+3)*ins+1+T+((9*(M+T)+3)*outs+1)+((3*(M+T)+1)*42+1)

theorem invokeSchedule_runs (ins outs : List (BankRoute scheduleScratch))
    {B : Block 40} {s result : Store 18} {callIn callOut : Store 40} {T M : Nat}
    (scratch : s 19 = []) (fit : boundedStore s M)
    (load : routeStore ins (scheduleFrame s) = twoStores s callIn)
    (exec : B.Run callIn T callOut)
    (save : routeStore outs (twoStores s callOut) = twoStores result callOut) :
    ∃ t ≤ scheduleCallTime ins.length outs.length M T,
      (invokeSchedule ins outs B).Run (scheduleFrame s) t (scheduleFrame result) := by
  have initial : boundedStore (scheduleFrame s) M := boundedTwoStores fit (show boundedStore (fun _ : Bank 40 => []) M from fun _ => Nat.zero_le M)
  have src := routeBlock_runs scheduleScratch ins (scheduleFrame s)
    ((twoStores_left s (fun _ : Bank 40 => []) 19).trans scratch)
  rw [load] at src
  have size := routed_bound ins (scheduleFrame s) M initial
  rw [load] at size
  have inSize (j : Bank 40) : (callIn j).length ≤ M := by
    have h := size (callBank j)
    rw [twoStores_right] at h
    exact h
  have outSize : boundedStore callOut (M+T) := fun j =>
    (grow_on_bank exec j).trans (Nat.add_le_add_right (inSize j) T)
  have mid : boundedStore (twoStores s callOut) (M+T) :=
    boundedTwoStores (fun j => (fit j).trans (Nat.le_add_right M T)) outSize
  have dst := routeBlock_runs scheduleScratch outs (twoStores s callOut)
    ((twoStores_left s callOut 19).trans scratch)
  rw [save] at dst
  obtain ⟨r,hr,reset⟩ := blankBanks_runs callOut (M+T) outSize
  have ht₁ := routeTime_bound ins (scheduleFrame s) M initial
  have ht₂ := routeTime_bound outs (twoStores s callOut) (M+T) mid
  have run := Block.seq_run src (Block.seq_run (lift_next_run s exec)
    (Block.seq_run dst (lift_next_run result reset)))
  exact ⟨_,by unfold scheduleCallTime; omega,run⟩

#print axioms invokeSchedule_runs

end WidthPaper.ReductionComplete.Normalize
