import ScheduleBody
import ScheduleSize

set_option autoImplicit false

namespace WidthPaper.ReductionComplete.Normalize

open ReadTwo CNFCompiler CNFTrace FinalHard.Blocks

private theorem address_nonzero (s : SAT3) (h : CNFTrace.live (CanonicalTrace.source s)) :
    0 < addressWidth (CanonicalTrace.source s) := by
  by_contra bad
  have zeros : addressWidth (CanonicalTrace.source s) ≤ 0 := by omega
  have rows := (Nat.clog_le_iff_le_pow (by decide : 1 < (2 : Nat))).mp zeros
  have two := h.2
  simp only [pow_zero] at rows
  omega

def scheduleCanonicalBudget (L : Nat) (zero : Bool) : Nat :=
  scheduleBodyBudget L (6*L) (L+1) (2*L) (3*L) (scheduleUniformCapacity L) zero

private theorem scheduleGateBudget_mono {a b : Nat} (h : a ≤ b) :
    scheduleGateBudget a ≤ scheduleGateBudget b :=
  scheduleCallTime_mono _ _ h (by omega)

private theorem excludeCallCost_mono {L base base' k k' rows rows' f f' M M' : Nat}
    (b : base ≤ base') (kCap : k ≤ k') (r : rows ≤ rows') (c : f ≤ f') (m : M ≤ M') :
    excludeCallCost L base k rows f M ≤ excludeCallCost L base' k' rows' f' M' := by
  unfold excludeCallCost
  apply scheduleCallTime_mono _ _ m
  unfold oneExclusionCost
  dsimp only
  gcongr

private theorem failureFactorBudget_mono {L base base' k k' rows rows' M : Nat}
    (b : base ≤ base') (w : k ≤ k') (r : rows ≤ rows') :
    failureFactorBudget L base k rows M ≤ failureFactorBudget L base' k' rows' M := by
  let e (x : Nat) := excludeCallCost L base k rows x x
  let e' (x : Nat) := excludeCallCost L base' k' rows' x x
  let g := scheduleGateBudget
  have eMono (x y : Nat) (h : x ≤ y) : e x ≤ e' y := excludeCallCost_mono b w r h h
  have a := eMono M M le_rfl
  have b₁ := scheduleGateBudget_mono (Nat.add_le_add_left a M)
  have c := eMono _ _ (Nat.add_le_add (Nat.add_le_add_left a M) b₁)
  have d := scheduleGateBudget_mono (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_left a M) b₁) c)
  have f := scheduleGateBudget_mono (Nat.add_le_add
    (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_left a M) b₁) c) d)
  dsimp only [failureFactorBudget]
  change e M+g (M+e M)+_+_+_+_ ≤ e' M+g (M+e' M)+_+_+_+_
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add a b₁) c) d |> fun t => Nat.add_le_add t f)
    (Nat.add_le_add_right (Nat.mul_le_mul_left 3
      (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_left a M) b₁) c) d) f)) 1)

private theorem scheduleBodyBudget_mono {L base base' k k' rows rows' n n' M : Nat} (zero : Bool)
    (b : base ≤ base') (w : k ≤ k') (r : rows ≤ rows') (c : n ≤ n') :
    scheduleBodyBudget L base k rows n M zero ≤ scheduleBodyBudget L base' k' rows' n' M zero := by
  have f := failureFactorBudget_mono (L:=L) (M:=M) b w r
  simp only [scheduleBodyBudget,scanEnvelope]
  have v : variableBudget zero L base k rows M ≤ variableBudget zero L base' k' rows' M := by
    cases zero
    · exact Nat.add_le_add_left f _
    · exact Nat.add_le_add_left f _
  exact Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add
    (Nat.add_le_add_right (Nat.mul_le_mul (Nat.add_le_add_right v 5) c) 1)
    (Nat.mul_le_mul_left _ w)) _) _

private theorem gateEnvelope_min (L : Nat) : 6*L+(L+1)+6 ≤ gateOrdinalEnvelope L := by
  dsimp only [gateOrdinalEnvelope]
  omega

set_option maxRecDepth 2048 in
set_option maxHeartbeats 3000000 in
theorem scheduleNormative_runs (s : SAT3) (zero : Bool) (h : CNFTrace.live (CanonicalTrace.source s))
    (positive : 0 < (normalized (CanonicalTrace.source s)).length) :
    let p := CanonicalTrace.source s
    let n := p.n
    let k := addressWidth p
    let q := primedScheduleStore (paddedAddressWord s) (seedWire zero).reverse n k zero
    let net := Emitter.scheduledNet p zero positive
    ∃ t ≤ scheduleCanonicalBudget s.word.length zero, ∃ z,
      (scheduleBody zero).Run (scheduleFrame q) t (scheduleFrame z) ∧
      z 7 = (gateStream net.gates.toList).reverse ∧ z 8 = marks net.output := by
  dsimp only
  let p := CanonicalTrace.source s
  let n := p.n
  let k := addressWidth p
  let L := s.word.length
  let B := gateOrdinalEnvelope L
  let M := scheduleUniformCapacity L
  have nCap : n ≤ 3*L := CanonicalTrace.source_bit_bound s
  have kCap : k ≤ L+1 := source_address_small s
  have rows : (paddedRankedSourceRows s).length ≤ 2*L := by
    rw [paddedRankedSourceRows_length]
    exact (CanonicalTrace.padded_count_bound s positive).2
  have mins : 2*n+k+6 ≤ B := by have hb := gateEnvelope_min L; omega
  have base : 2*n+k+1 ≤ M := by dsimp only [M,scheduleUniformCapacity]; omega
  have seedFit : boundedStore (primedScheduleStore (paddedAddressWord s) (seedWire zero).reverse n k zero) M := by
    apply primedSchedule_bounded
    · have cap : (paddedAddressWord s).length ≤ paddedAddressCost L := rawPaddedWireCap s
      dsimp only [M,scheduleUniformCapacity]
      omega
    · have lim : (seedWire zero).length ≤ 12 := by cases zero <;> decide
      rw [List.length_reverse]
      dsimp only [M,scheduleUniformCapacity]
      omega
    · dsimp only [M,scheduleUniformCapacity]
      omega
  have sizes := sourceGateOrdinalCap s zero positive
  let table := (Emitter.cachedRows p positive).get
  have tab : table = rowClause p positive := funext (Emitter.cachedRows_at p positive)
  have bodyCost := scheduleBodyBudget_mono (L:=L) (M:=M) zero
    (show 2*n ≤ 6*L by omega) kCap rows nCap
  cases zero with
  | false =>
    let pins := onePins n k
    let tag := pins.address ⟨0,address_nonzero s h⟩
    let number := @publicRankOne n k
    let output := (programOne pins table).run []
    let m := 2*n+k
    have valid : CodeValid output.2 := by
      change CodeValid ((programOne pins table).run []).2
      rw [tab]
      exact (checkedOne p positive).valid
    have count : m+output.2.length ≤ B := by
      simpa only [Emitter.scheduledNet,Emitter.numberSchedule,if_false,Bool.false_eq_true,
        List.size_toArray,List.length_map,p,n,k,table,output,pins,m,L,B] using sizes
    have word := scheduleWire_bound number m output.2 valid FinalEmitter.publicRankOne_bound B count
    have cap : TableFits number (2*n+k+(if false then 1 else 0)) M output.2 := by
      change m+output.2.length ≤ M ∧ (scheduleWire number m output.2).length ≤ M
      dsimp only [M,scheduleUniformCapacity,B] at word ⊢
      change m+output.2.length ≤ B at count
      constructor <;> omega
    have pi (i : Fin p.n) : number (pins.selector i true) = 2*i.val ∧
        number (pins.selector i false) = 2*i.val+1 := ⟨rfl,rfl⟩
    have noTag : false = true → number tag = 2*n+k := fun e => nomatch e
    have ready := @scheduleBody_runs (AddrVars (Fin n) (Fin k)) s positive false pins tag number M
      (oneAddressPins_consecutive n k) pi noTag seedFit base cap
    obtain ⟨u,hu,z,run,wire,result⟩ := ready
    change u ≤ scheduleBodyBudget L (2*n) k (paddedRankedSourceRows s).length n M false at hu
    have time : u ≤ scheduleCanonicalBudget L false := hu.trans bodyCost
    refine ⟨u,time,z,run,?_,?_⟩
    · change z 7 = (gateStream (Emitter.scheduledNet p false positive).gates.toList).reverse
      rw [Emitter.scheduledNet_one]
      change z 7 = scheduleWire number m ((programOne pins (rowClause p positive)).run []).2
      rw [← tab]
      exact wire
    · change z 8 = marks (Emitter.scheduledNet p false positive).output
      rw [Emitter.scheduledNet_one]
      change z 8 = selectorRank ((programOne pins (rowClause p positive)).run []).1 number m
      rw [← tab]
      exact result
  | true =>
    let pins := zeroPins n k
    let tag : ZeroVars (Fin n) (Fin k) := .inr ()
    let number := @publicRankZero n k
    let output := (programZero pins tag table).run []
    let m := 2*n+k+1
    have valid : CodeValid output.2 := by
      change CodeValid ((programZero pins tag table).run []).2
      rw [tab]
      exact (checkedZero p positive).valid
    have count : m+output.2.length ≤ B := by
      simpa only [Emitter.scheduledNet,Emitter.numberSchedule,if_true,
        List.size_toArray,List.length_map,p,n,k,table,output,pins,m,tag,L,B] using sizes
    have word := scheduleWire_bound number m output.2 valid FinalEmitter.publicRankZero_bound B count
    have cap : TableFits number (2*n+k+(if true then 1 else 0)) M output.2 := by
      change m+output.2.length ≤ M ∧ (scheduleWire number m output.2).length ≤ M
      dsimp only [M,scheduleUniformCapacity,B] at word ⊢
      constructor <;> omega
    have pi (i : Fin p.n) : number (pins.selector i true) = 2*i.val ∧
        number (pins.selector i false) = 2*i.val+1 := ⟨rfl,rfl⟩
    have tagAt : true = true → number tag = 2*n+k := fun _ => rfl
    have ready := @scheduleBody_runs (ZeroVars (Fin n) (Fin k)) s positive true pins tag number M
      (zeroAddressPins_consecutive n k) pi tagAt seedFit base cap
    obtain ⟨u,hu,z,run,wire,result⟩ := ready
    change u ≤ scheduleBodyBudget L (2*n) k (paddedRankedSourceRows s).length n M true at hu
    have time : u ≤ scheduleCanonicalBudget L true := hu.trans bodyCost
    refine ⟨u,time,z,run,?_,?_⟩
    · change z 7 = (gateStream (Emitter.scheduledNet p true positive).gates.toList).reverse
      rw [Emitter.scheduledNet_zero]
      change z 7 = scheduleWire number m ((programZero pins tag (rowClause p positive)).run []).2
      rw [← tab]
      exact wire
    · change z 8 = marks (Emitter.scheduledNet p true positive).output
      rw [Emitter.scheduledNet_zero]
      change z 8 = selectorRank ((programZero pins tag (rowClause p positive)).run []).1 number m
      rw [← tab]
      exact result

#print axioms scheduleNormative_runs

end WidthPaper.ReductionComplete.Normalize
