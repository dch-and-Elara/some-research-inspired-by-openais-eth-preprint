import ScheduleNormative
import ScheduleSourceSeed

set_option autoImplicit false

namespace WidthPaper.ReductionComplete.Normalize

open ReadTwo CNFCompiler CNFTrace FinalHard.Blocks StackWire

open private WidthPaper.ReductionComplete.Normalize.FrontierWork from AddressGateInput

private abbrev entryLeftWork (zero : Bool) := WidthPaper.ReductionComplete.Normalize.FrontierWork zero
abbrev entryWork (zero : Bool) := entryLeftWork zero+14

def seedBankRoute (zero : Bool) : SeedBanks (entryWork zero) :=
  let a := firstBanks (entryLeftWork zero) 12
  let b := nextBanks (entryLeftWork zero) 12
  ⟨a (frontierRows zero),b 3,b 1,b 4,b 5,b 8⟩

def gateSourceBlock (zero : Bool) : Block (entryWork zero+62) :=
  let d := entryWork zero
  (liftBlock (firstBanks d 60) (gateInputFromSource zero)).seq
    ((loadScheduleSeed (seedBankRoute zero) zero).seq
      (liftBlock (nextBanks d 60) (scheduleBody zero)))

def gateSourceBudget (L : Nat) (zero : Bool) : Nat :=
  gateInputCost L+6*(paddedAddressCost L+12)+300*L+50*(L+1)+320+scheduleCanonicalBudget L zero

set_option maxHeartbeats 2000000 in
theorem gateSourceBlock_retainsDense_runs (s : SAT3) (zero : Bool)
    (h : CNFTrace.live (CanonicalTrace.source s))
    (positive : 0 < (normalized (CanonicalTrace.source s)).length) :
    let net := Emitter.scheduledNet (CanonicalTrace.source s) zero positive
    ∃ t ≤ gateSourceBudget s.word.length zero, ∃ pre z,
      (gateSourceBlock zero).Run ((gateSourceBlock zero).machine.initial s.word).stack t
        (twoStores pre (scheduleFrame z)) ∧
      z 7 = (gateStream net.gates.toList).reverse ∧ z 8 = marks net.output ∧
      pre (seedBankRoute zero).fresh = marks (net.inputs+(seedBits zero).length) ∧
      pre (seedBankRoute zero).remaining = marks (CanonicalTrace.source s).n := by
  dsimp only
  let p := CanonicalTrace.source s
  let n := p.n
  let k := addressWidth p
  let initial := gateInputFromSource zero
  obtain ⟨a,ha,src,first,table⟩ := gateInputFromSource_runs s zero
  let pre := twoStores src (seededRegisterStore n k zero)
  let blank : Store 60 := fun _ => []
  have firstRun := lift_first_run blank first
  have setup : twoStores (initial.machine.initial s.word).stack blank =
      ((gateSourceBlock zero).machine.initial s.word).stack :=
    @twoStores_initial (entryWork zero) 60 initial (gateSourceBlock zero) s.word
  change (liftBlock (firstBanks (entryWork zero) 60) initial).Run
    (twoStores (initial.machine.initial s.word).stack blank) a (twoStores pre blank) at firstRun
  rw [setup] at firstRun
  let route := seedBankRoute zero
  have tbl : pre route.table = paddedAddressWord s :=
    (twoStores_left src _ (frontierRows zero)).trans table
  have wd : pre route.width = marks k := (twoStores_right src _ 3).trans rfl
  have pins : pre route.halfPins = marks (2*n) := (twoStores_right src _ 1).trans rfl
  have vars : pre route.remaining = marks n := (twoStores_right src _ 4).trans rfl
  have ord : pre route.fresh = marks (2*n+k+seedExtra zero) := (twoStores_right src _ 5).trans rfl
  have wr : pre route.seed = (seedWire zero).reverse := (twoStores_right src _ 8).trans rfl
  obtain ⟨b,hb,prime⟩ := loadScheduleSeed_runs route zero pre (paddedAddressWord s)
    (seedWire zero).reverse n k tbl wd pins vars ord wr
  obtain ⟨c,hc,z,body,file,result⟩ := scheduleNormative_runs s zero h positive
  have all := Block.seq_run firstRun (Block.seq_run prime (lift_next_run pre body))
  have ss : (seedWire zero).reverse.length ≤ 12 := by rw [List.length_reverse]; cases zero <;> decide
  have pp := rawPaddedWireCap s
  have nn : n ≤ 3*s.word.length := CanonicalTrace.source_bit_bound s
  have kk : k ≤ s.word.length+1 := source_address_small s
  refine ⟨a+(b+c),?_,pre,z,all,file,result,?_,vars⟩
  · change a ≤ gateInputCost s.word.length at ha
    change b ≤ 6*((paddedAddressWord s).length+(seedWire zero).reverse.length)+100*n+50*k+320 at hb
    change c ≤ scheduleCanonicalBudget s.word.length zero at hc
    unfold gateSourceBudget
    omega
  · rw [ord]
    cases zero <;> rfl

theorem gateSourceBlock_runs (s : SAT3) (zero : Bool)
    (h : CNFTrace.live (CanonicalTrace.source s))
    (pos : 0 < (normalized (CanonicalTrace.source s)).length) :
    let net := Emitter.scheduledNet (CanonicalTrace.source s) zero pos
    ∃ t ≤ gateSourceBudget s.word.length zero, ∃ pre z,
      (gateSourceBlock zero).Run ((gateSourceBlock zero).machine.initial s.word).stack t
        (twoStores pre (scheduleFrame z)) ∧
      z 7 = (gateStream net.gates.toList).reverse ∧ z 8 = marks net.output ∧
      pre (seedBankRoute zero).fresh = marks (net.inputs+(seedBits zero).length) := by
  obtain ⟨t,ht,pre,z,run,gates,pin,inputs,_⟩ := gateSourceBlock_retainsDense_runs s zero h pos
  exact ⟨t,ht,pre,z,run,gates,pin,inputs⟩

private def finishReversedWord {k : Nat} (B : Block k) (src : Bank k) : Machine :=
  (B.seq ((clear 1).seq (move src 1))).machine

private theorem finishReversedWord_runs {k : Nat} (B : Block k) (src : Bank k)
    (different : src ≠ 1) (notInput : src ≠ 0) (raw w : Word) (out : Store k) (t : Nat)
    (run : B.Run (B.machine.initial raw).stack t out) (read : out src = w.reverse) :
    ∃ u ≤ 7*t+2,
      (finishReversedWord B src).Runs ((finishReversedWord B src).initial raw) u w := by
  let blank := put out (1 : Bank k) []
  have first := clear_run (1 : Bank k) out
  have last := move_run src (1 : Bank k) different.symm blank
  have keep : blank src = out src := put_other _ different _
  rw [keep,read,show blank 1 = [] from put_here ..,List.reverse_reverse,List.length_reverse,List.append_nil] at last
  have runAll := Block.seq_run run (Block.seq_run first last)
  have field : put (put blank src []) (1 : Bank k) w (1 : Bank k) = w := put_here ..
  have growth := grow_on_bank run (1 : Bank k)
  have empty : (B.machine.initial raw).stack 1 = [] := rfl
  rw [empty,List.length_nil,Nat.zero_add] at growth
  have sourceEmpty : (B.machine.initial raw).stack src = [] := by
    change (if src.val = 0 then raw else []) = []
    have hn : src.val ≠ 0 := fun a => notInput (Fin.ext a)
    rw [if_neg hn]
  have wordBound := grow_on_bank run src
  rw [read,sourceEmpty,List.length_reverse,List.length_nil,Nat.zero_add] at wordBound
  refine ⟨t+(3*(out 1).length+1+(3*w.length+1)),by omega,?_⟩
  exact field ▸ runAll.physical

def gateStreamMachine (zero : Bool) : Machine :=
  finishReversedWord (gateSourceBlock zero) (nextBanks (entryWork zero) 60 (scheduleBank 7))

set_option maxHeartbeats 1200000 in
theorem gateStreamMachine_runs (s : SAT3) (zero : Bool)
    (h : CNFTrace.live (CanonicalTrace.source s))
    (positive : 0 < (normalized (CanonicalTrace.source s)).length) :
    let net := Emitter.scheduledNet (CanonicalTrace.source s) zero positive
    ∃ t ≤ 7*gateSourceBudget s.word.length zero+2,
      (gateStreamMachine zero).Runs ((gateStreamMachine zero).initial s.word) t (gateStream net.gates.toList) := by
  dsimp only
  let d := entryWork zero
  let source := nextBanks d 60 (scheduleBank 7)
  let net := Emitter.scheduledNet (CanonicalTrace.source s) zero positive
  obtain ⟨a,ha,pre,z,body,word,_,_⟩ := gateSourceBlock_runs s zero h positive
  have take : twoStores pre (scheduleFrame z) source = (gateStream net.gates.toList).reverse :=
    (twoStores_right pre (scheduleFrame z) (scheduleBank 7)).trans
      ((twoStores_left z (fun _ : Bank 40 => []) 7).trans word)
  have d1 : source ≠ 1 := (bank_groups_disjoint (1 : Bank d) (scheduleBank 7)).symm
  have d0 : source ≠ 0 := (bank_groups_disjoint (0 : Bank d) (scheduleBank 7)).symm
  obtain ⟨t,ht,run⟩ := finishReversedWord_runs (gateSourceBlock zero) source d1 d0 s.word _
    (twoStores pre (scheduleFrame z)) a body take
  exact ⟨t,by omega,run⟩

#print axioms gateSourceBlock_retainsDense_runs
#print axioms gateSourceBlock_runs
#print axioms gateStreamMachine_runs

end WidthPaper.ReductionComplete.Normalize
