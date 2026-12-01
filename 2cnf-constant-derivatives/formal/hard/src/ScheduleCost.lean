import ScheduleSource
import AddressPadPoly

set_option autoImplicit false

namespace WidthPaper.ReductionComplete.Normalize

open StackWire FinalHard.Blocks

private theorem scheduleGatePolynomial {m : Nat → Nat} (hm : StepPolynomial m) :
    StepPolynomial (fun l => scheduleGateBudget (m l)) := by
  let c := StepPolynomial.constant
  have u := ((c 22).mul hm).add (c 20)
  have t := hm.add u
  have ins := (((c 9).mul hm).add (c 3)).mul (c 4)
  have outs := (((c 9).mul t).add (c 3)).mul (c 3)
  have clr := (((c 3).mul t).add (c 1)).mul (c 42)
  exact (((((ins.add (c 1)).add u).add (outs.add (c 1))).add (clr.add (c 1))))

private theorem excludePolynomial {base k rows u m : Nat → Nat}
    (b : StepPolynomial base) (hk : StepPolynomial k) (hr : StepPolynomial rows)
    (hu : StepPolynomial u) (hm : StepPolynomial m) :
    StepPolynomial (fun l => excludeCallCost l (base l) (k l) (rows l) (u l) (m l)) := by
  let c := StepPolynomial.constant
  let p := paddedAddressCost_poly
  have num := (((b.add hk).add hu).add (c 1)).add ((((c 2).mul hk).add (c 2)).mul hr)
  let left := (((((c 74).mul p).add (c 16)).mul p).add (c 1)).add ((((c 3).mul hr).add (c 1)))
  let count := ((((c 100).mul (num.add (c 1))).add (c 7)).mul hk).add ((c 500).mul (num.add (c 1)))
  have inner := ((((c 24).mul hu).add (c 29)).add (((count.add (c 13)).mul hr).add (c 1)))
  let vs := left.add inner
  let t := hm.add vs
  have ins := (((c 9).mul hm).add (c 3)).mul (c 8)
  have outs := (((c 9).mul t).add (c 3)).mul (c 3)
  have clr := (((c 3).mul t).add (c 1)).mul (c 42)
  exact (((((ins.add (c 1)).add vs).add (outs.add (c 1))).add (clr.add (c 1))))

private theorem failurePolynomial {base k rows m : Nat → Nat}
    (b : StepPolynomial base) (hk : StepPolynomial k) (hr : StepPolynomial rows) (hm : StepPolynomial m) :
    StepPolynomial (fun l => failureFactorBudget l (base l) (k l) (rows l) (m l)) := by
  let c := StepPolynomial.constant
  let a := excludePolynomial b hk hr hm hm
  let v := hm.add a
  let g := scheduleGatePolynomial v
  let v₂ := v.add g
  let b' := excludePolynomial b hk hr v₂ v₂
  let v₃ := v₂.add b'
  let h := scheduleGatePolynomial v₃
  let v₄ := v₃.add h
  let j := scheduleGatePolynomial v₄
  let all := (((a.add g).add b').add h).add j
  exact all.add ((((c 3).mul (v₄.add j)).add (c 1)))

theorem ordinalPolynomial : StepPolynomial gateOrdinalEnvelope := by
  let c := StepPolynomial.constant
  let l := StepPolynomial.identity
  let n := (c 3).mul l
  let k := l.add (c 1)
  let rows := (c 2).mul l
  let rowFactor := ((((c 2).mul k).add (c 2)).mul rows)
  let gates := ((c 6).add k).add (((c 10).add ((c 2).mul rowFactor)).mul n)
  exact (((((c 2).mul n).add k).add (c 1)).add gates)

private theorem capacityPolynomial : StepPolynomial scheduleUniformCapacity := by
  let c := StepPolynomial.constant
  let b := ordinalPolynomial
  have w := (((c 4).mul b).add (c 4)).mul b
  exact (((paddedAddressCost_poly.add w).add ((c 2).mul b)).add (c 30))

set_option maxRecDepth 2048 in
theorem canonicalSchedulePolynomial (zero : Bool) :
    StepPolynomial (fun l => scheduleCanonicalBudget l zero) := by
  let c := StepPolynomial.constant
  let l := StepPolynomial.identity
  let n := (c 3).mul l
  let k := l.add (c 1)
  let pins := (c 6).mul l
  let rows := (c 2).mul l
  let gate := scheduleGatePolynomial capacityPolynomial
  let fail := failurePolynomial pins k rows capacityPolynomial
  let guard := (gate.add (c 3)).mul k
  let tail := (c 2).mul gate
  cases zero
  · let body := (((((c 3).mul gate).add fail).add (c 5)).mul n).add (c 1)
    exact (((body.add guard).add tail).add (c 1))
  · let body := (((((c 5).mul gate).add fail).add (c 5)).mul n).add (c 1)
    exact (((body.add guard).add tail).add (c 1))

theorem gateSourcePolynomial (zero : Bool) : StepPolynomial (fun L => gateSourceBudget L zero) := by
  let c := StepPolynomial.constant
  let l := StepPolynomial.identity
  have b := ((c 6).mul (paddedAddressCost_poly.add (c 12)))
  have prep := (((gateInputEnvelope_poly.add b).add ((c 300).mul l)).add ((c 50).mul (l.add (c 1)))).add (c 320)
  obtain ⟨C,e,bound⟩ := prep.add (canonicalSchedulePolynomial zero)
  refine ⟨C,e,?_⟩
  intro L
  have mono := gateInput_envelope L
  have total := bound L
  change gateInputEnvelope L+6*(paddedAddressCost L+12)+300*L+
    50*(L+1)+320+scheduleCanonicalBudget L zero ≤ C*(L+1)^e at total
  change gateInputCost L+6*(paddedAddressCost L+12)+300*L+50*(L+1)+320+
    scheduleCanonicalBudget L zero ≤ C*(L+1)^e
  omega

theorem uniformGateStream (zero : Bool) :
    ∃ C e : Nat, ∀ (s : SAT3) (_h : CNFTrace.live (CanonicalTrace.source s))
      (pos : 0 < (CNFTrace.normalized (CanonicalTrace.source s)).length),
      ∃ t ≤ C*(s.word.length+1)^e,
        (gateStreamMachine zero).Runs ((gateStreamMachine zero).initial s.word) t
          (gateStream (Emitter.scheduledNet (CanonicalTrace.source s) zero pos).gates.toList) := by
  let c := StepPolynomial.constant
  obtain ⟨C,e,bound⟩ := (((c 7).mul (gateSourcePolynomial zero)).add (c 2))
  refine ⟨C,e,?_⟩
  intro s h pos
  obtain ⟨t,ht,run⟩ := gateStreamMachine_runs s zero h pos
  exact ⟨t,ht.trans (bound s.word.length),run⟩

#print axioms canonicalSchedulePolynomial
#print axioms gateSourcePolynomial
#print axioms uniformGateStream

end WidthPaper.ReductionComplete.Normalize
