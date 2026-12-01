import AddressGateWalk
import AddressSchedule
import PhysicalOrder

set_option autoImplicit false

namespace WidthPaper.ReductionComplete.Normalize

open ReadTwo CNFCompiler CNFTrace

/-- Ordered input numbers used by the walk. This concerns only the pin
numbering supplied by the caller, independently of any gate computation. -/
def consecutivePins {I : Type} {k : Nat} (number : I → Nat) (pin : Fin k → I) :
    List (Fin k) → Nat → Prop
  | [], _ => True
  | y::ys, i => number (pin y) = i ∧ consecutivePins number pin ys (i+1)

theorem addressWalkOutput_exact {I : Type} {k : Nat} (number : I → Nat)
    (inputs : Nat) (pin : Fin k → I) (j : Fin (2^k)) (ys : List (Fin k))
    (base : Nat) (numbered : consecutivePins number pin ys base)
    (old : Table I) (acc : Register I) :
    let f := Emitter.registerNumber number inputs
    let bits := ys.map (fun y => j.val.testBit y.val)
    let expected := addressWalkOutput bits base (inputs+old.length) (f acc)
    let actual := (addressAnd pin j ys acc).run old
    actual.2.map (Emitter.numberGate f) =
        old.map (Emitter.numberGate f)++expected.1 ∧
      inputs+actual.2.length = expected.2.1 ∧ f actual.1 = expected.2.2 := by
  let f := Emitter.registerNumber number inputs
  induction ys generalizing base old acc with
  | nil => exact ⟨(List.append_nil _).symm,rfl,rfl⟩
  | cons y ys ih =>
    obtain ⟨id,next⟩ := numbered
    cases bit : j.val.testBit y.val
    · let a := old++[Gate.not (.inl (pin y))]
      let b := a++[Gate.and acc (.inr old.length)]
      have exec : (addressAnd pin j (y::ys) acc).run old =
          (addressAnd pin j ys (.inr a.length)).run b := by
        simp only [addressAnd,selectBit,bit,Bool.false_eq_true,if_false]
        rfl
      have fresh : inputs+b.length = inputs+old.length+1+1 := by
        simp only [b,a,List.length_append,List.length_singleton,Nat.add_assoc]
      have accID : f (.inr a.length) = inputs+old.length+1 := by
        simp only [f,Emitter.registerNumber,a,List.length_append,List.length_singleton,Nat.add_assoc]
      have oldGates : b.map (Emitter.numberGate f) =
          old.map (Emitter.numberGate f)++[Gate.not base,Gate.and (f acc) (inputs+old.length)] := by
        simp only [b,a,List.map_append,List.map_cons,List.map_nil,Emitter.numberGate,
          show f (.inl (pin y)) = base from id,show f (.inr old.length) = inputs+old.length from rfl,
          List.append_assoc,List.singleton_append]
      have rest := ih (base+1) next b (.inr a.length)
      dsimp only at rest ⊢
      dsimp only [f] at accID oldGates
      rw [fresh,accID,oldGates] at rest
      rw [exec]
      simpa only [List.map_cons,bit,addressWalkOutput,addressStepGates,negativePinGates,
        selectPinOrdinal,nextAndOrdinal,if_false,Bool.false_eq_true,List.singleton_append,List.append_assoc]
        using rest
    · let b := old++[Gate.and acc (.inl (pin y))]
      have exec : (addressAnd pin j (y::ys) acc).run old =
          (addressAnd pin j ys (.inr old.length)).run b := by
        simp only [addressAnd,selectBit,bit,if_true]
        rfl
      have fresh : inputs+b.length = inputs+old.length+1 := by
        simp only [b,List.length_append,List.length_singleton,Nat.add_assoc]
      have oldGates : b.map (Emitter.numberGate f) =
          old.map (Emitter.numberGate f)++[Gate.and (f acc) base] := by
        simp only [b,List.map_append,List.map_cons,List.map_nil,Emitter.numberGate,
          show f (.inl (pin y)) = base from id]
      have rest := ih (base+1) next b (.inr old.length)
      dsimp only at rest ⊢
      dsimp only [f] at oldGates
      rw [fresh,oldGates] at rest
      rw [exec]
      simpa only [List.map_cons,bit,addressWalkOutput,addressStepGates,negativePinGates,
        selectPinOrdinal,nextAndOrdinal,if_true,List.nil_append,List.append_assoc]
        using rest

private theorem consecutivePins_map {I : Type} {k m : Nat} (number : I → Nat)
    (pin : Fin k → I) (emb : Fin m → Fin k) (ys : List (Fin m)) (start : Nat) :
    consecutivePins number pin (ys.map emb) start ↔
      consecutivePins number (pin ∘ emb) ys start := by
  induction ys generalizing start with
  | nil => rfl
  | cons y ys ih => simp only [List.map_cons,consecutivePins,Function.comp_apply,ih]

theorem consecutivePins_finRange {I : Type} (number : I → Nat) {k : Nat}
    (pin : Fin k → I) (start : Nat) (h : ∀ y, number (pin y) = start+y.val) :
    consecutivePins number pin (List.finRange k) start := by
  induction k generalizing start with
  | zero => trivial
  | succ k ih =>
    rw [List.finRange_succ]
    refine ⟨by simpa only [Fin.val_zero,Nat.add_zero] using h 0,?_⟩
    apply (consecutivePins_map number pin Fin.succ (List.finRange k) (start+1)).mpr
    apply ih (pin ∘ Fin.succ) (start+1)
    intro y
    rw [Function.comp_apply,h]
    change start+(y.val+1) = start+1+y.val
    omega

theorem oneAddressPins_consecutive (n k : Nat) :
    consecutivePins publicRankOne (onePins n k).address (List.finRange k) (2*n) :=
  consecutivePins_finRange _ _ _ (fun _ => rfl)

theorem zeroAddressPins_consecutive (n k : Nat) :
    consecutivePins publicRankZero (zeroPins n k).address (List.finRange k) (2*n) :=
  consecutivePins_finRange _ _ _ (fun _ => rfl)

#print axioms oneAddressPins_consecutive
#print axioms zeroAddressPins_consecutive



#print axioms addressWalkOutput_exact

end WidthPaper.ReductionComplete.Normalize

