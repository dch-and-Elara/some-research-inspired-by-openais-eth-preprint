import AddressXorRows
import AddressGateEqualitySpec

set_option autoImplicit false

namespace WidthPaper.ReductionComplete.Normalize

open ReadTwo CNFCompiler CNFTrace

def bitsOfAddress {k : Nat} (j : Fin (2^k)) : Word :=
  (List.finRange k).map (fun i => j.val.testBit i.val)

def addressSequence {k : Nat} : Word → List (Fin (2^k)) → Prop
  | _, [] => True
  | bits, j::js => bits = bitsOfAddress j ∧ addressSequence (bumpAddressBits bits) js

def maskedAddresses {α : Type} : List α → Word → List α
  | j::js, b::bs => if b then j::maskedAddresses js bs else maskedAddresses js bs
  | _, _ => []

private theorem xorRowsEmit_true (bits tail : Word) (pin fresh acc : Nat) :
    xorRowsEmit bits (true::tail) pin fresh acc =
      let e := addressEqualityOutput bits pin fresh
      let rest := xorRowsEmit (bumpAddressBits bits) tail pin (e.2.1+1) e.2.1
      ((e.1++[Gate.xor acc e.2.2])++rest.1,rest.2.1,rest.2.2) := rfl



theorem xorRowsEmit_exact {I : Type} {k : Nat} (number : I → Nat)
    (inputs : Nat) (pin : Fin k → I) (base : Nat)
    (numbered : consecutivePins number pin (List.finRange k) base)
    (js : List (Fin (2^k))) (bits mask : Word) (path : addressSequence bits js)
    (size : mask.length = js.length) (old : Table I) (acc : Register I) :
    let f := Emitter.registerNumber number inputs
    let expected := xorRowsEmit bits mask base (inputs+old.length) (f acc)
    let actual := (xorRows pin (maskedAddresses js mask) acc).run old
    actual.2.map (Emitter.numberGate f) =
      old.map (Emitter.numberGate f)++expected.1 ∧
    inputs+actual.2.length = expected.2.1 ∧ f actual.1 = expected.2.2 := by
  let f := Emitter.registerNumber number inputs
  induction js generalizing bits mask old acc with
  | nil =>
    cases mask with
    | nil => exact ⟨(List.append_nil _).symm,rfl,rfl⟩
    | cons b bs => simp at size
  | cons j js ih =>
    cases mask with
    | nil => simp at size
    | cons b bs =>
      have hs : bs.length = js.length := Nat.succ.inj size
      obtain ⟨rfl,tail⟩ := path
      cases b with
      | false =>
        simpa only [xorRowsEmit,maskedAddresses,Bool.false_eq_true,if_false,List.nil_append]
          using ih (bumpAddressBits (bitsOfAddress j)) bs tail hs old acc
      | true =>
        let eq := (addressEq pin j).run old
        let mid := eq.2++[Gate.xor acc eq.1]
        let reg : Register I := .inr eq.2.length
        let bits := bitsOfAddress j
        let test := addressEqualityOutput bits base (inputs+old.length)
        have head := addressEqualityOutput_exact number inputs pin j base numbered old
        change eq.2.map (Emitter.numberGate f) = old.map (Emitter.numberGate f)++test.1 ∧
          inputs+eq.2.length = test.2.1 ∧ f eq.1 = test.2.2 at head
        have front :
            mid.map (Emitter.numberGate f) =
              old.map (Emitter.numberGate f)++(test.1++[Gate.xor (f acc) test.2.2]) := by
          simp only [mid,List.map_append,List.map_cons,List.map_nil,Emitter.numberGate,head.1,head.2.2,List.append_assoc]
        have fresh : inputs+mid.length = test.2.1+1 := by
          simp only [mid,List.length_append,List.length_singleton,← Nat.add_assoc,head.2.1]
        have physicalReg : f reg = test.2.1 := head.2.1
        have go : (xorRows pin (maskedAddresses (j::js) (true::bs)) acc).run old =
            (xorRows pin (maskedAddresses js bs) reg).run mid := rfl
        have rest := ih (bumpAddressBits bits) bs tail hs mid reg
        dsimp only at rest ⊢
        dsimp only [f] at front physicalReg
        rw [front,fresh,physicalReg] at rest
        rw [go]
        simpa only [xorRowsEmit_true,bits,test,List.append_assoc] using rest

private theorem advanceBitsOfAddress {k : Nat} (j : Fin (2^k)) :
    advanceAddress j.val (List.replicate k false) = bitsOfAddress j := by
  apply List.ext_getElem
  · simp only [advanceAddress_length,List.length_replicate,bitsOfAddress,List.length_map,List.length_finRange]
  · intro i h₀ h₁
    have bit := advanceAddress_zero_get k j.val i j.isLt
    rw [List.getElem?_eq_getElem h₀,Option.getD_some] at bit
    rw [bit]
    simp only [bitsOfAddress,List.getElem_map,List.getElem_finRange,Fin.coe_cast]

private theorem sequenceFromProjected {k : Nat} (js : List (Fin (2^k))) (bits : Word)
    (read : ∀ i : Fin js.length, advanceAddress i.val bits = bitsOfAddress (js.get i)) :
    addressSequence bits js := by
  induction js generalizing bits with
  | nil => trivial
  | cons j js ih =>
    refine ⟨read ⟨0,by simp⟩,ih (bumpAddressBits bits) ?_⟩
    intro i
    have shift (t : Nat) : advanceAddress t (bumpAddressBits bits) = advanceAddress (t+1) bits := by
      induction t with
      | zero => rfl
      | succ t step => exact congrArg bumpAddressBits step
    have stop : i.val+1 < (j::js).length := by
      simp only [List.length_cons]
      exact Nat.add_lt_add_right i.isLt 1
    have cast : advanceAddress (i.val+1) bits = bitsOfAddress (js.get i) := read ⟨i.val+1,stop⟩
    rw [shift]
    exact cast

theorem addressSequence_initial (k : Nat) :
    addressSequence (List.replicate k false) (List.finRange (2^k)) := by
  apply sequenceFromProjected
  intro i
  have id : ((List.finRange (2^k)).get i).val = i.val := by
    simp only [List.get_eq_getElem,List.getElem_finRange,Fin.coe_cast]
  simpa only [id] using advanceBitsOfAddress ((List.finRange (2^k)).get i)

#print axioms addressSequence_initial



#print axioms xorRowsEmit_exact

end WidthPaper.ReductionComplete.Normalize

