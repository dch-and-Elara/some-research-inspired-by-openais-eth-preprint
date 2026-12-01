import AddressFrontier
import AddressGateRegistersInit

set_option autoImplicit false

namespace WidthPaper.ReductionComplete.Normalize

open ReadTwo FinalHard.Blocks StackWire

private def setupRegisterAfter {d : Nat} (prior : Block d) (seed width : Bank d) (zero : Bool) :
    Block (d+14) :=
  let l := firstBanks d 12
  let r := nextBanks d 12
  (liftBlock l prior).seq
    ((copyForward (l seed) (r 0) (r 7)).seq
      ((copyForward (l width) (r 3) (r 7)).seq
        (liftBlock r (prepareRegisterSeed zero))))

private theorem setupRegisterAfter_runs {d : Nat} {prior : Block d} (seed width : Bank d)
    (n k : Nat) (zero : Bool) {raw : Word} {u : Nat} {old : Store d}
    (start : prior.Run (prior.machine.initial raw).stack u old)
    (seedOnBank : old seed = marks n++false::seedWire zero) (widthOnBank : old width = marks k) :
    ∃ t ≤ u+20*n+7*k+70+(6*(marks n++false::seedWire zero).length+2)+(6*k+2),
      (setupRegisterAfter prior seed width zero).Run
        ((setupRegisterAfter prior seed width zero).machine.initial raw).stack t
        (twoStores old (seededRegisterStore n k zero)) := by
  let l := firstBanks d 12
  let r := nextBanks d 12
  let empty : Store 12 := fun _ => []
  let fields := marks n++false::seedWire zero
  have first := lift_first_run empty start
  have init : twoStores (prior.machine.initial raw).stack empty =
      ((setupRegisterAfter prior seed width zero).machine.initial raw).stack :=
    twoStores_initial prior (setupRegisterAfter prior seed width zero) raw
  rw [init] at first
  have ne₀ : r 0 ≠ r 7 := fun eq => (by decide : (0 : Bank 12) ≠ 7) (r.injective eq)
  have ne₃ : r 3 ≠ r 7 := fun eq => (by decide : (3 : Bank 12) ≠ 7) (r.injective eq)
  have yes := copyForward_runs (l seed) (r 0) (r 7)
    (bank_groups_disjoint _ _) (bank_groups_disjoint _ _) ne₀ (twoStores old empty)
      (show twoStores old empty (r 7) = [] from twoStores_right old empty 7)
  dsimp only [l,r] at yes
  simp only [twoStores_left,twoStores_right,twoStores_put_next,seedOnBank,
    show empty 0 = [] from rfl,List.append_nil] at yes
  let m := put empty 0 fields
  have wk := copyForward_runs (l width) (r 3) (r 7)
    (bank_groups_disjoint _ _) (bank_groups_disjoint _ _) ne₃ (twoStores old m)
      (show twoStores old m (r 7) = [] from (twoStores_right old m 7).trans rfl)
  dsimp only [l,r] at wk
  simp only [twoStores_left,twoStores_right,twoStores_put_next,widthOnBank,
    show m 3 = [] from rfl,List.append_nil,marks_len] at wk
  have fmt : put m 3 (marks k) = seedRegisterInput fields k := by
    funext j
    fin_cases j <;> rfl
  rw [fmt] at wk
  obtain ⟨b,hb,h⟩ := prepareRegisterSeed_runs n k zero
  have all := Block.seq_run first (Block.seq_run yes (Block.seq_run wk (lift_next_run old h)))
  exact ⟨u+(6*fields.length+2+(6*k+2+b)),by
    change _ ≤ u+20*n+7*k+70+(6*fields.length+2)+(6*k+2)
    omega,all⟩

private abbrev SeedWork (zero : Bool) := (gateSeedFromSource zero).work
private abbrev AddressWork := addressRowsMachine.work
private abbrev CombinedWork (zero : Bool) := SeedWork zero+AddressWork+2
private abbrev FrontierWork (zero : Bool) := CombinedWork zero+28
private abbrev frontierSeed (zero : Bool) :=
  firstBanks (CombinedWork zero) 26 (firstBanks (SeedWork zero) AddressWork 1)
private abbrev frontierWidth (zero : Bool) := nextBanks (CombinedWork zero) 26 completedWidthBank

def frontierRows (zero : Bool) : Bank (FrontierWork zero) := nextBanks (CombinedWork zero) 26 1

def gateInputFromSource (zero : Bool) : Block (FrontierWork zero+14) :=
  setupRegisterAfter (addressFrontier zero) (frontierSeed zero) (frontierWidth zero) zero

def gateInputCost (L : Nat) : Nat := addressFrontierCost L+100*L+180

set_option maxHeartbeats 1000000 in
theorem gateInputFromSource_runs (s : SAT3) (zero : Bool) :
    let n := (CanonicalTrace.source s).n
    let k := CNFTrace.addressWidth (CanonicalTrace.source s)
    ∃ t ≤ gateInputCost s.word.length, ∃ pre,
      (gateInputFromSource zero).Run ((gateInputFromSource zero).machine.initial s.word).stack t
        (twoStores pre (seededRegisterStore n k zero)) ∧
      pre (frontierRows zero) = paddedAddressWord s := by
  dsimp only
  let n := (CanonicalTrace.source s).n
  let k := CNFTrace.addressWidth (CanonicalTrace.source s)
  let fields := marks n++false::seedWire zero
  obtain ⟨a,ha,seed,rest,tab,ready,hs,ht,hk⟩ := addressFrontier_runs s zero
  let old := twoStores (twoStores seed rest) tab
  have seedOnBank : old (frontierSeed zero) = fields :=
    (twoStores_left (twoStores seed rest) tab _).trans ((twoStores_left seed rest 1).trans hs)
  have widthOnBank : old (frontierWidth zero) = marks k := (twoStores_right (twoStores seed rest) tab _).trans hk
  obtain ⟨t,htime,run⟩ := setupRegisterAfter_runs (frontierSeed zero) (frontierWidth zero) n k zero
    ready seedOnBank widthOnBank
  have length : fields.length ≤ n+13 := by
    have len : (seedWire zero).length ≤ 12 := by cases zero <;> decide
    simp only [fields,List.length_append,marks_len,List.length_cons]
    omega
  have nCap : n ≤ 3*s.word.length := CanonicalTrace.source_bit_bound s
  have lk : Nat.clog 2 s.word.length ≤ s.word.length+1 :=
    (Nat.clog_le_iff_le_pow (by decide)).mpr (by
      have p : s.word.length+1 < 2^(s.word.length+1) := Nat.lt_two_pow_self
      omega)
  have kCap : k ≤ s.word.length+1 := (CanonicalTrace.address_bit_bound s).trans lk
  change t ≤ a+20*n+7*k+70+(6*fields.length+2)+(6*k+2) at htime
  exact ⟨t,by unfold gateInputCost; omega,old,run,(twoStores_right (twoStores seed rest) tab 1).trans ht⟩

#print axioms gateInputFromSource_runs

end WidthPaper.ReductionComplete.Normalize

