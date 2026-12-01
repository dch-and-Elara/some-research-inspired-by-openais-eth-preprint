import ScheduleFinish
import ScheduleSeedFields

set_option autoImplicit false

namespace WidthPaper.ReductionComplete.Normalize

open ReadTwo CNFCompiler CNFTrace FinalHard.Blocks StackWire

def seedScheduleTable {I : Type} (zero : Bool) : Table I := (seedBits zero).map Gate.const

def seedProd {I : Type} (zero : Bool) : Register I := .inr (if zero then 2 else 0)
def seedOmit {I : Type} (zero : Bool) : Register I := .inr (if zero then 3 else 0)
def seedRight {I : Type} : Register I := .inr 1

def scheduleBody (zero : Bool) : Block 60 :=
  (scheduleScan zero).seq (if zero then finalZeroBlock else finalOneBlock)

def finishedBuilder {I : Type} {n k : Nat} (zero : Bool) (p : Pins I n k)
    (rows : Fin (2^k) → Finset (Fin n × Bool)) (tag : I) : Builder I (Register I) := do
  let (prod,omitted,right) ← scanned zero p rows (List.finRange n) (seedProd zero) (seedOmit zero) seedRight
  if zero then finishZeroSpec tag p.address omitted right
  else emit (.xor prod right)

theorem finishedBuilder_exact {I : Type} {n k : Nat} (zero : Bool) (p : Pins I n k)
    (rows : Fin (2^k) → Finset (Fin n × Bool)) (tag : I) :
    (finishedBuilder zero p rows tag).run (seedScheduleTable zero) =
      (if zero then programZero p tag rows else programOne p rows).run [] := by
  cases zero <;> rfl

theorem scanIndices_finRange {n : Nat} : scanIndices 0 (List.finRange n) := by
  have aux (xs : List (Fin n)) (base : Nat)
      (exactIndex : ∀ i : Fin xs.length, (xs.get i).val = base+i.val) :
      scanIndices base xs := by
    induction xs generalizing base with
    | nil => trivial
    | cons x xs ih =>
      have z := exactIndex ⟨0,by simp⟩
      refine ⟨by simpa using z,ih (base+1) ?_⟩
      intro i
      have lt := i.isLt
      have q := exactIndex ⟨i.val+1,Nat.add_lt_add_right lt 1⟩
      change (xs.get i).val = base+(i.val+1) at q
      rw [q]
      omega
  apply aux
  intro j
  simp only [List.get_eq_getElem,List.getElem_finRange,Fin.coe_cast,Nat.zero_add]

theorem seedEncoding_exact {I : Type} (number : I → Nat) (inputs : Nat) (zero : Bool) :
    scheduleWire number inputs (seedScheduleTable zero) = (seedWire zero).reverse := by
  cases zero <;> rfl

theorem primedSchedule_semantics {I : Type} (s : SAT3) (number : I → Nat) (zero : Bool) :
    let n := (CanonicalTrace.source s).n
    let k := addressWidth (CanonicalTrace.source s)
    let inputs := 2*n+k+(if zero then 1 else 0)
    ScanStore s number inputs (2*n) 0 n (2*n+k) (seedScheduleTable zero) (seedProd zero) (seedOmit zero)
      (seedRight : Register I) (primedScheduleStore (paddedAddressWord s) (seedWire zero).reverse n k zero) := by
  dsimp only
  refine ⟨rfl,rfl,rfl,rfl,rfl,rfl,?_,?_,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  · cases zero <;> rfl
  · exact (seedEncoding_exact number _ zero).symm

theorem primedSchedule_bounded (table seed : Word) (n k M : Nat) (zero : Bool)
    (tb : table.length ≤ M) (sb : seed.length ≤ M) (ub : 2*n+k+6 ≤ M) :
    boundedStore (primedScheduleStore table seed n k zero) M := by
  intro j
  cases zero <;> fin_cases j <;>
    simp [primedScheduleStore,seedExtra,marks_len] <;> omega

def scheduleBodyBudget (L base k rows n M : Nat) (zero : Bool) : Nat :=
  scanEnvelope L base k rows zero n M+(scheduleGateBudget M+3)*k+2*scheduleGateBudget M+1

set_option maxHeartbeats 1000000 in
theorem scheduleBody_runs {I : Type} (s : SAT3)
    (live : 0 < (normalized (CanonicalTrace.source s)).length) (zero : Bool)
    (p : Pins I (CanonicalTrace.source s).n (addressWidth (CanonicalTrace.source s)))
    (tag : I) (number : I → Nat) (M : Nat) :
    let n := (CanonicalTrace.source s).n
    let k := addressWidth (CanonicalTrace.source s)
    let inputs := 2*n+k+(if zero then 1 else 0)
    let base := 2*n
    let q := primedScheduleStore (paddedAddressWord s) (seedWire zero).reverse n k zero
    let w := (Emitter.cachedRows (CanonicalTrace.source s) live).get
    let goal := (if zero then programZero p tag w else programOne p w).run []
    consecutivePins number p.address (List.finRange k) base →
    (∀ i, number (p.selector i true) = 2*i.val ∧ number (p.selector i false) = 2*i.val+1) →
    (zero = true → number tag = 2*n+k) →
    boundedStore q M → 2*n+k+1 ≤ M → TableFits number inputs M goal.2 →
    ∃ t ≤ scheduleBodyBudget s.word.length base k (paddedRankedSourceRows s).length n M zero, ∃ z,
      (scheduleBody zero).Run (scheduleFrame q) t (scheduleFrame z) ∧
      z 7 = scheduleWire number inputs goal.2 ∧ z 8 = selectorRank goal.1 number inputs := by
  dsimp only
  intro order selectors tagNumber fit bounds endCap
  let n := (CanonicalTrace.source s).n
  let k := addressWidth (CanonicalTrace.source s)
  let inputs := 2*n+k+(if zero then 1 else 0)
  let w := (Emitter.cachedRows (CanonicalTrace.source s) live).get
  let q := primedScheduleStore (paddedAddressWord s) (seedWire zero).reverse n k zero
  let old : Table I := seedScheduleTable zero
  let step := (scanned zero p w (List.finRange n) (seedProd zero) (seedOmit zero) seedRight).run old
  have finishCap :
      TableFits number inputs M ((finishedBuilder zero p w tag).run old).2 := by
    rw [finishedBuilder_exact]
    exact endCap
  have scanCap : TableFits number inputs M step.2 := by
    let tail : Builder I (Register I) := if zero then finishZeroSpec tag p.address step.1.2.1 step.1.2.2
      else emit (.xor step.1.1 step.1.2.2)
    have ap : AppendsGates tail := by
      unfold tail
      split
      · exact finishZero_appends _ _ _ _
      · exact appends_emit _
    exact TableFits.before (p := tail) finishCap ap
  have seedState : ScanStore s number inputs (2*n) 0 (List.finRange n).length (2*n+k)
      old (seedProd zero) (seedOmit zero) seedRight q := by
    rw [List.length_finRange]
    exact primedSchedule_semantics s number zero
  change 2*n+k+1 ≤ M at bounds
  have ordBound : 2*(0+(List.finRange n).length)+1 ≤ M := by
    simp only [List.length_finRange,Nat.zero_add]
    omega
  obtain ⟨u,hu,z,scan,st,fitAfter⟩ := scheduleScan_runs s live zero p number inputs (2*n) order
    selectors (List.finRange n) 0 (2*n+k) scanIndices_finRange old
    (seedProd zero) (seedOmit zero) seedRight q M seedState fit ordBound scanCap
  have after : FinishFields number inputs step.2 z := ⟨st.next,st.wire,st.scratch⟩
  have a : z 10 = selectorRank step.1.1 number inputs := st.prodReg
  have b : z 11 = selectorRank step.1.2.1 number inputs := st.omittedReg
  have c : z 12 = selectorRank step.1.2.2 number inputs := st.rightReg
  have storedTag : z 18 = marks (2*n+k) := st.tagOn
  have pinBase : z 2 = marks (2*n) := st.pin
  have fuel : z 1 = List.replicate k false := st.bits
  have headTime : u ≤ scanEnvelope s.word.length (2*n) k (paddedRankedSourceRows s).length zero n M := by
    simpa only [List.length_finRange] using hu
  cases zero with
  | false =>
    obtain ⟨v,hv,last⟩ := gateFinish_run after M true 10 12 (by decide) (by decide) step.1.1 step.1.2.2 a c fitAfter
    let done := (emit (.xor step.1.1 step.1.2.2)).run step.2
    let out := saveStep number inputs z 8 done
    have spec : done = (programOne p w).run [] := finishedBuilder_exact false p w tag
    have atOut := saveStep_at number inputs z 8 done
    have fields := after.step done
    refine ⟨u+v,?_,out,Block.seq_run scan last,?_,?_⟩
    · change u+v ≤ scanEnvelope s.word.length (2*n) k (paddedRankedSourceRows s).length false n M+
        (scheduleGateBudget M+3)*k+2*scheduleGateBudget M+1
      omega
    · rw [spec] at fields
      exact fields.wire
    · rw [spec] at atOut
      exact atOut
  | true =>
    have d : z 18 = selectorRank (.inl tag) number inputs := by
      change z 18 = marks (number tag)
      rw [tagNumber rfl]
      exact storedTag
    have finish : TableFits number inputs M ((finishZeroSpec tag p.address step.1.2.1 step.1.2.2).run step.2).2 :=
      finishCap
    obtain ⟨v,hv,out,last,endFields,result,_⟩ := finalZero_runs number inputs (2*n) M
      tag p.address order (by omega) step.2 z after step.1.2.1 step.1.2.2 b c d pinBase fuel fitAfter finish
    have spec : (finishZeroSpec tag p.address step.1.2.1 step.1.2.2).run step.2 = (programZero p tag w).run [] :=
      finishedBuilder_exact true p w tag
    rw [spec] at endFields result
    refine ⟨u+v,?_,out,Block.seq_run scan last,endFields.wire,result⟩
    change u+v ≤ scanEnvelope s.word.length (2*n) k (paddedRankedSourceRows s).length true n M+
      (scheduleGateBudget M+3)*k+2*scheduleGateBudget M+1
    change v ≤ (scheduleGateBudget M+3)*k+2*scheduleGateBudget M+1 at hv
    omega

#print axioms scheduleBody_runs

end WidthPaper.ReductionComplete.Normalize
