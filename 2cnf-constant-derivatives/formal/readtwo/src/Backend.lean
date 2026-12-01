import Budget

namespace WidthPaper.ReadTwo.Complete

set_option autoImplicit false

noncomputable def solveEventWord (target : Bool) : Program :=
  .then (.primitive Budget.machine) (.primitive (dpMachine target))

/-- Binary budget input, bounded event alphabet, and one explicit physical
run all the way to the exact DP answer. The polynomial is in the actual
event-word length including the binary budget. -/
theorem solveEventWord_runs (target : Bool) (digits : Word) (es : List EventCode) :
    ∃ steps ≤ 24*((Budget.input digits es).length+2)^2,
      (solveEventWord target).Runs (Budget.input digits es) steps
        [executableAccept (es.map decodeEvent) target (readDigits 0 digits)] := by
  let C := (Budget.input digits es).length+2
  let M := es.length
  let D := digits.length
  let E := (eventWord es).length
  have eventLower : M ≤ E := by
    change es.length ≤ (eventWord es).length
    induction es with
    | nil => rfl
    | cons e es ih =>
      simp only [eventWord,List.flatMap_cons,List.length_append,codeWord,List.length_replicate,
        List.length_cons,List.length_nil] at *
      omega
  have fieldLen : (StackLookup.field digits).length = 2*D+1 := by
    unfold D
    induction digits with
    | nil => rfl
    | cons b bs ih => simp [StackLookup.field,ih]; omega
  have hC : C = 2*D+1+E+2 := by simp [C,Budget.input,fieldLen,E]
  obtain ⟨a,ha,hr⟩ := Budget.program_runs digits es
  obtain ⟨b,hb,hs⟩ := dp_capped_runs target es (readDigits 0 digits)
  have boundA : a ≤ 8*C^2+4*C := by
    have h₀ : M+1 ≤ C := by omega
    have h₁ : 2*D+6 ≤ 8*C := by omega
    have hm := Nat.mul_le_mul h₀ h₁
    have eq : C*(8*C) = 8*C^2 := by ring
    rw [eq] at hm
    change a ≤ (M+1)*(2*D+6)+2*E+2*D+1 at ha
    omega
  have boundB : b ≤ 2*C^2+7*C+6 := by
    have hC' : M ≤ C := by omega
    have hM := Nat.pow_le_pow_left hC' 2
    change b ≤ E+2*M^2+6*M+6 at hb
    omega
  have hsquare : C ≤ C^2 := by
    rw [pow_two]
    exact (Nat.mul_one C).symm.trans_le (Nat.mul_le_mul_left C (by omega))
  refine ⟨a+1+b,?_,.then hr hs⟩
  change a+1+b ≤ 24*C^2
  omega

#print axioms solveEventWord_runs

end WidthPaper.ReadTwo.Complete
