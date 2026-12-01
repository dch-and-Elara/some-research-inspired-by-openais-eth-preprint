import AddressGateEquality

set_option autoImplicit false

namespace WidthPaper.ReductionComplete.Normalize

open ReadTwo

theorem addressWalkOutput_count (bits : Word) (pin fresh acc : Nat) :
    let x := addressWalkOutput bits pin fresh acc
    x.2.1 = fresh+x.1.length ∧ x.1.length ≤ 2*bits.length ∧ x.2.2 ≤ max acc x.2.1 := by
  induction bits generalizing pin fresh acc with
  | nil => exact ⟨rfl,le_rfl,le_max_left _ _⟩
  | cons bit bits ih =>
    let next := nextAndOrdinal bit fresh
    let suffix := addressWalkOutput bits (pin+1) (next+1) next
    obtain ⟨freshLen,cap,reg⟩ := ih (pin+1) (next+1) next
    change suffix.2.1 = next+1+suffix.1.length at freshLen
    change suffix.1.length ≤ 2*bits.length at cap
    change suffix.2.2 ≤ max next suffix.2.1 at reg
    have order : next ≤ suffix.2.1 := by omega
    rw [max_eq_right order] at reg
    have stepLen : (addressStepGates bit pin fresh acc).length+fresh = next+1 := by
      cases bit
      · change 2+fresh = fresh+1+1
        omega
      · change 1+fresh = fresh+1
        omega
    have width : (addressStepGates bit pin fresh acc).length ≤ 2 := by cases bit <;> simp [addressStepGates,negativePinGates]
    change suffix.2.1 = fresh+(addressStepGates bit pin fresh acc++suffix.1).length ∧
      (addressStepGates bit pin fresh acc++suffix.1).length ≤ 2*(bit::bits).length ∧
      suffix.2.2 ≤ max acc suffix.2.1
    rw [List.length_append,List.length_cons]
    exact ⟨by omega,by omega,reg.trans (le_max_right _ _)⟩

theorem addressEqualityOutput_count (bits : Word) (pin fresh : Nat) :
    let x := addressEqualityOutput bits pin fresh
    x.2.1 = fresh+x.1.length ∧ x.1.length ≤ 2*bits.length+1 ∧ x.2.2 ≤ x.2.1 := by
  dsimp only [addressEqualityOutput]
  obtain ⟨number,cap,result⟩ := addressWalkOutput_count bits pin (fresh+1) fresh
  simp only [List.length_cons]
  refine ⟨by omega,by omega,?_⟩
  have lower : fresh ≤ (addressWalkOutput bits pin (fresh+1) fresh).2.1 := by omega
  simpa only [max_eq_right lower] using result

#print axioms addressWalkOutput_count
#print axioms addressEqualityOutput_count

end WidthPaper.ReductionComplete.Normalize

