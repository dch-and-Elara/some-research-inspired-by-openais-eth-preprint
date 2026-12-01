import ScheduleGate

set_option autoImplicit false

namespace WidthPaper.ReductionComplete.Normalize

open ReadTwo CNFCompiler CNFTrace FinalHard.Blocks StackWire

private abbrev hb := firstBanks 12 26
private abbrev gb (j : Bank 12) : Bank 40 := nextBanks 12 26 (firstBanks 12 12 j)
private abbrev eb (j : Bank 12) : Bank 40 := nextBanks 12 26 (nextBanks 12 12 j)

def scheduleSignBank (sign : Bool) : Bank 18 := if sign then 16 else 17

private def excludeIns (sign : Bool) : List (BankRoute scheduleScratch) :=
  [send 0 (hb 0) (by decide), send 17 (hb 2) (by decide),
   send 3 (hb 4) (by decide),
   send (scheduleSignBank sign) (hb 8) (by cases sign <;> decide),
   send 6 (gb 5) (by decide), send 7 (gb 8) (by decide),
   send 1 (eb 0) (by decide), send 2 (eb 3) (by decide)]

private def excludeOuts (dst : Bank 18) (hd : dst ≠ 19) : List (BankRoute scheduleScratch) :=
  [receive (gb 5) 6 (by decide), receive (gb 8) 7 (by decide), receive (eb 4) dst hd]

def scheduleExclusion (sign : Bool) (dst : Bank 18)
    (hd : dst ≠ 19 := by decide) : Block 60 :=
  invokeSchedule (excludeIns sign) (excludeOuts dst hd) emitExcludesFromRows

/-- The persistent fields are also used by the outer variable loop. -/
structure ScheduleContext {I : Type} (s : SAT3) (number : I → Nat) (inputs base : Nat)
    (i : Fin (CanonicalTrace.source s).n) (old : Table I) (q : Store 18) : Prop where
  rows : q 0 = paddedAddressWord s
  bits : q 1 = List.replicate (addressWidth (CanonicalTrace.source s)) false
  pin : q 2 = marks base
  index : q 3 = marks i.val
  next : q 6 = marks (inputs+old.length)
  wire : q 7 = scheduleWire number inputs old
  trueBit : q 16 = [true]
  falseBit : q 17 = [false]
  scratch : q 19 = []

def excludeCallCost (L base k rows fresh M : Nat) : Nat :=
  scheduleCallTime 8 3 M (oneExclusionCost L (base+k+fresh+1+(2*k+2)*rows) k rows fresh)

theorem scheduleExclusion_runs {I : Type} (s : SAT3)
    (h : 0 < (CNFTrace.normalized (CanonicalTrace.source s)).length)
    (i : Fin (CanonicalTrace.source s).n) (sign : Bool)
    (p : Pins I (CanonicalTrace.source s).n (addressWidth (CanonicalTrace.source s)))
    (number : I → Nat) (inputs base : Nat)
    (pinOrder : consecutivePins number p.address (List.finRange (addressWidth (CanonicalTrace.source s))) base)
    (old : Table I) (q : Store 18) (M : Nat)
    (dst : Bank 18) (hd : dst ≠ 19) (context : ScheduleContext s number inputs base i old q)
    (fit : boundedStore q M) :
    let k := addressWidth (CanonicalTrace.source s)
    let rows := (paddedRankedSourceRows s).length
    let f := Emitter.registerNumber number inputs
    let done := (excludes p (Emitter.cachedRows (CanonicalTrace.source s) h).get i sign).run old
    ∃ t ≤ excludeCallCost s.word.length base k rows (inputs+old.length) M,
      (scheduleExclusion sign dst hd).Run (scheduleFrame q) t
        (scheduleFrame (saveScheduleResult q dst (scheduleWire number inputs done.2)
          (inputs+done.2.length) (f done.1))) := by
  dsimp only
  let k := addressWidth (CanonicalTrace.source s)
  let seed := List.replicate k false
  let fresh := inputs+old.length
  let tin := twoStores (hitStreamState (paddedAddressWord s) [] (sign,i.val))
    (xorRowsStore seed [] (scheduleWire number inputs old) base fresh 0)
  have signValue : q (scheduleSignBank sign) = [sign] := by
    cases sign
    · exact context.falseBit
    · exact context.trueBit
  let empty : Store 12 := fun _ => []
  have blank₂ : (fun _ : Bank 26 => ([] : Word)) = twoStores empty empty := by
    funext j
    unfold twoStores
    split <;> rfl
  have blank₃ : (fun _ : Bank 40 => ([] : Word)) = twoStores empty (twoStores empty empty) := by
    have b : (fun _ : Bank 40 => ([] : Word)) = twoStores empty (fun _ : Bank 26 => []) := by
      funext j
      unfold twoStores
      split <;> rfl
    exact b.trans (congrArg (twoStores empty) blank₂)
  have init : routeStore (excludeIns sign) (scheduleFrame q) = twoStores q tin := by
    simp only [excludeIns,routeStore,List.foldl_cons,List.foldl_nil,scheduleFrame,blank₃,send,
      twoStores_left,twoStores_put_next,twoStores_put_first,
      context.rows,context.falseBit,context.index,signValue,context.next,context.wire,
      context.bits,context.pin]
    congr 1
    unfold tin xorRowsStore
    congr 1
    · funext j
      fin_cases j <;> rfl
    · congr 1
      · funext j
        fin_cases j <;> rfl
      · funext j
        fin_cases j <;> rfl
  obtain ⟨u,hu,core⟩ := exactPhysicalExcludes_runs s h i sign p number inputs base pinOrder old
  let done := (excludes p (Emitter.cachedRows (CanonicalTrace.source s) h).get i sign).run old
  let reg := Emitter.registerNumber number inputs done.1
  let next := inputs+done.2.length
  let wire := scheduleWire number inputs done.2
  let z := twoStores (hitStreamState [] [] (sign,i.val))
    (xorRowsStore (advanceAddress (paddedRankedSourceRows s).length seed) [] wire base next reg)
  have harvest :
      routeStore (excludeOuts dst hd) (twoStores q z) =
        twoStores (saveScheduleResult q dst wire next reg) z := by
    have nextOn : z (gb 5) = marks next := rfl
    have wireOn : z (gb 8) = wire := rfl
    have regOn : z (eb 4) = marks reg := rfl
    simp only [excludeOuts,routeStore,List.foldl_cons,List.foldl_nil,receive,
      twoStores_right,twoStores_put_first,nextOn,wireOn,regOn,saveScheduleResult]
  obtain ⟨t,ht,run⟩ := invokeSchedule_runs _ _ context.scratch fit init core harvest
  exact ⟨t,ht.trans (scheduleCallTime_mono 8 3 le_rfl hu),run⟩

#print axioms scheduleExclusion_runs

end WidthPaper.ReductionComplete.Normalize
