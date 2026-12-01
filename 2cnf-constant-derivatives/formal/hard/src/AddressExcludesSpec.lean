import AddressExcludes
import AddressXorRowsSpec
import AddressMembershipSpec

set_option autoImplicit false

namespace WidthPaper.ReductionComplete.Normalize

open ReadTwo CNFCompiler CNFTrace

private theorem maskedAddresses_filter {I : Type} (js : List I) (p : I → Bool) :
    maskedAddresses js (js.map p) = js.filter p := by
  induction js with
  | nil => rfl
  | cons j js ih =>
    cases b : p j <;> simp [maskedAddresses,b,ih]

theorem paddedMask_exact (s : SAT3)
    (h : 0 < (CNFTrace.normalized (CanonicalTrace.source s)).length)
    (i : Fin (CanonicalTrace.source s).n) (sign : Bool) :
    ((paddedRankedSourceRows s).map (fun c => decide ((sign,i.val) ∈ c))) =
      (List.finRange (2^addressWidth (CanonicalTrace.source s))).map
        (fun j => decide ((i,sign) ∈ (Emitter.cachedRows (CanonicalTrace.source s) h).get j)) := by
  apply List.ext_getElem
  · simp only [List.length_map,List.length_finRange,paddedRankedSourceRows_length]
  · intro raw inLeft inRight
    have inside : raw < 2^addressWidth (CanonicalTrace.source s) := by
      simpa only [List.length_map,paddedRankedSourceRows_length] using inLeft
    let j : Fin (2^addressWidth (CanonicalTrace.source s)) := ⟨raw,inside⟩
    have bit := paddedMembershipFlag_exact s h j i sign
    rw [show j.val = raw from rfl,List.getElem?_eq_getElem inLeft] at bit
    have place : (List.finRange (2^addressWidth (CanonicalTrace.source s)))[raw]'(by
        simpa only [List.length_finRange] using inside) = j := by
      apply Fin.ext
      simp only [List.getElem_finRange,Fin.coe_cast,j]
    simpa only [List.getElem_map,place,Emitter.cachedRows_at] using Option.some.inj bit

theorem paddedHits_exact (s : SAT3)
    (h : 0 < (CNFTrace.normalized (CanonicalTrace.source s)).length)
    (i : Fin (CanonicalTrace.source s).n) (sign : Bool) :
    maskedAddresses (List.finRange (2^addressWidth (CanonicalTrace.source s)))
      ((paddedRankedSourceRows s).map (fun c => decide ((sign,i.val) ∈ c))) =
      rowHits (Emitter.cachedRows (CanonicalTrace.source s) h).get i sign := by
  rw [paddedMask_exact s h i sign,maskedAddresses_filter]
  rfl

theorem excludesGateOutput_exact {I : Type} (s : SAT3)
    (h : 0 < (CNFTrace.normalized (CanonicalTrace.source s)).length)
    (i : Fin (CanonicalTrace.source s).n) (sign : Bool)
    (p : Pins I (CanonicalTrace.source s).n (addressWidth (CanonicalTrace.source s)))
    (number : I → Nat) (inputs base : Nat)
    (quoted : consecutivePins number p.address
      (List.finRange (addressWidth (CanonicalTrace.source s))) base)
    (old : Table I) :
    let k := addressWidth (CanonicalTrace.source s)
    let f := Emitter.registerNumber number inputs
    let mask := (paddedRankedSourceRows s).map (fun c => decide ((sign,i.val) ∈ c))
    let result := excludesGateOutput (List.replicate k false) mask base (inputs+old.length)
    let actual := (excludes p (Emitter.cachedRows (CanonicalTrace.source s) h).get i sign).run old
    actual.2.map (Emitter.numberGate f) =
      old.map (Emitter.numberGate f)++result.1 ∧
    inputs+actual.2.length = result.2.1 ∧ f actual.1 = result.2.2 := by
  dsimp only
  let k := addressWidth (CanonicalTrace.source s)
  let mask := (paddedRankedSourceRows s).map (fun c => decide ((sign,i.val) ∈ c))
  let old' : Table I := old++[Gate.const true]
  have count : mask.length = (List.finRange (2^k)).length := by
    simp only [mask,k,List.length_map,List.length_finRange,paddedRankedSourceRows_length]
  have body := xorRowsEmit_exact number inputs p.address base quoted (List.finRange (2^k))
    (List.replicate k false) mask (addressSequence_initial k) count old' (.inr old.length)
  dsimp only at body
  rw [show maskedAddresses (List.finRange (2^k)) mask =
    rowHits (Emitter.cachedRows (CanonicalTrace.source s) h).get i sign from paddedHits_exact s h i sign] at body
  have actual : (excludes p (Emitter.cachedRows (CanonicalTrace.source s) h).get i sign).run old =
      (xorRows p.address (rowHits (Emitter.cachedRows (CanonicalTrace.source s) h).get i sign)
        (.inr old.length)).run old' := rfl
  rw [actual]
  simpa only [old',k,mask,excludesGateOutput,Emitter.numberGate,Emitter.registerNumber,List.length_append,
    List.length_singleton,List.map_append,List.map_cons,List.map_nil,List.append_assoc,List.singleton_append] using body

#print axioms paddedHits_exact
#print axioms excludesGateOutput_exact

end WidthPaper.ReductionComplete.Normalize

