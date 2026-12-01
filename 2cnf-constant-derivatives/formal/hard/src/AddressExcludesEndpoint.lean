import AddressExcludesSpec

set_option autoImplicit false

namespace WidthPaper.ReductionComplete.Normalize

open ReadTwo CNFCompiler CNFTrace FinalHard.Blocks StackWire

def oneExclusionCost (L U k rows fresh : Nat) : Nat :=
  let C := paddedAddressCost L
  (74*C+16)*C+1+(3*rows+1)+(24*fresh+29+(((100*(U+1)+7)*k+500*(U+1)+13)*rows+1))

/-- Physical gate writer for one call of the canonical excludes
builder. The table is the actual word generated from the raw source.
The numbered old gate stream and next gate number are the ordinary
entry registers for a builder invocation. -/
theorem exactPhysicalExcludes_runs {I : Type} (s : SAT3)
    (h : 0 < (CNFTrace.normalized (CanonicalTrace.source s)).length)
    (i : Fin (CanonicalTrace.source s).n) (sign : Bool)
    (p : Pins I (CanonicalTrace.source s).n (addressWidth (CanonicalTrace.source s)))
    (number : I → Nat) (inputs base : Nat)
    (pinOrder : consecutivePins number p.address (List.finRange (addressWidth (CanonicalTrace.source s))) base)
    (old : Table I) :
    let k := addressWidth (CanonicalTrace.source s)
    let rows := (paddedRankedSourceRows s).length
    let fresh := inputs+old.length
    let U := base+k+fresh+1+(2*k+2)*rows
    let f := Emitter.registerNumber number inputs
    let done := (excludes p (Emitter.cachedRows (CanonicalTrace.source s) h).get i sign).run old
    let seed := List.replicate k false
    ∃ t ≤ oneExclusionCost s.word.length U k rows fresh,
      emitExcludesFromRows.Run
        (twoStores (hitStreamState (paddedAddressWord s) [] (sign,i.val))
          (xorRowsStore seed [] ((gateStream (old.map (Emitter.numberGate f))).reverse) base fresh 0))
        t
        (twoStores (hitStreamState [] [] (sign,i.val))
          (xorRowsStore (advanceAddress rows seed) []
            ((gateStream (done.2.map (Emitter.numberGate f))).reverse)
            base (inputs+done.2.length) (f done.1))) := by
  dsimp only
  let rows := (paddedRankedSourceRows s).length
  let fresh := inputs+old.length
  let k := addressWidth (CanonicalTrace.source s)
  let U := base+k+fresh+1+(2*k+2)*rows
  let f := Emitter.registerNumber number inputs
  let seed := List.replicate k false
  let wire := (gateStream (old.map (Emitter.numberGate f))).reverse
  have nonempty : 0 < (emitterRows s).length := by simpa only [emitterRows,List.length_map] using h
  have wlen : seed.length = k := by simp only [seed,List.length_replicate]
  have capPin : base+seed.length ≤ U := by rw [wlen]; dsimp only [U]; omega
  have capGate : fresh+1+(2*seed.length+2)*rows ≤ U := by rw [wlen]; dsimp only [U]; omega
  obtain ⟨t,ht,run⟩ := emitExcludesFromRows_runs s nonempty (sign,i.val) seed wire base fresh U capPin capGate
  have spec := excludesGateOutput_exact s h i sign p number inputs base pinOrder old
  dsimp only at spec
  let done := (excludes p (Emitter.cachedRows (CanonicalTrace.source s) h).get i sign).run old
  let mask := (paddedRankedSourceRows s).map (fun cs => decide ((sign,i.val) ∈ cs))
  let result := excludesGateOutput seed mask base fresh
  change done.2.map (Emitter.numberGate f) = old.map (Emitter.numberGate f)++result.1 ∧
    inputs+done.2.length = result.2.1 ∧ f done.1 = result.2.2 at spec
  have full : (gateStream (done.2.map (Emitter.numberGate f))).reverse =
       (gateStream result.1).reverse++wire := by
    rw [spec.1]
    simp only [gateStream,List.flatMap_append,List.reverse_append,wire]
  have count : mask.length = rows := List.length_map _
  change emitExcludesFromRows.Run _ t
    (twoStores (hitStreamState [] [] (sign,i.val))
      (xorRowsStore ((List.range mask.length).foldl (fun q _ => bumpAddressBits q) seed) []
        ((gateStream result.1).reverse++wire) base result.2.1 result.2.2)) at run
  rw [count,foldAdvanceAddress,← full,← spec.2.1,← spec.2.2] at run
  refine ⟨t,?_,run⟩
  change t ≤ oneExclusionCost s.word.length U k rows fresh
  simpa only [List.length_map,List.length_replicate,rows,seed,oneExclusionCost] using ht

#print axioms exactPhysicalExcludes_runs

end WidthPaper.ReductionComplete.Normalize

