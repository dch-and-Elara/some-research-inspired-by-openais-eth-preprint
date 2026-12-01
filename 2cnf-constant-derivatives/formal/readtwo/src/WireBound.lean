import Boundary

namespace WidthPaper.ReadTwo.Complete

set_option autoImplicit false

private theorem exact_budget_match (w : Word) (target : Bool) :
    (StackHeader.payload (StackDP.prepareRaw target w).2).length ≤ w.length+1 := by
  cases h : readRaw2CNF w with
  | none => simp [StackDP.prepareRaw,h,show StackHeader.payload 0 = [false] by rfl]
  | some p =>
    obtain ⟨x,tail⟩ := p
    cases tail with
    | cons a as => simp [StackDP.prepareRaw,h,show StackHeader.payload 0 = [false] by rfl]
    | nil =>
      by_cases ok : (x.word == w) && hasReadTwo x
      · have parts : (x.word == w) = true ∧ hasReadTwo x = true := by simpa only [Bool.and_eq_true] using ok
        have eq : x.word = w := beq_iff_eq.mp parts.1
        by_cases hu : !target && decide (x.used.card < x.n ∧ 0 < x.budget)
        · simp only [StackDP.prepareRaw,h,if_pos ok,if_pos hu]
          change 1 ≤ w.length+1
          omega
        · simp only [StackDP.prepareRaw,h,if_pos ok,if_neg hu]
          have digitLen : (StackHeader.payload x.budget).length ≤ (natWord x.budget).length := by
            rw [← numberWord_payload]
            simp [numberWord]
          have hw : (natWord x.budget).length ≤ w.length := by
            rw [← eq,Raw2CNF.word]
            simp only [List.length_append]
            omega
          exact (digitLen.trans hw).trans (by omega)
      · simp [StackDP.prepareRaw,h,ok,show StackHeader.payload 0 = [false] by rfl]

theorem scheduler_wire_length (target : Bool) (w : Word) :
    (requiredIntermediate target w).length ≤ 2360*(w.length+1) := by
  let prep := StackDP.prepareRaw target w
  let es := prep.1.map matchingCode
  let digits := StackHeader.payload prep.2
  have hd : digits.length ≤ w.length+1 := exact_budget_match w target
  have he : (eventWord es).length ≤ 262*es.length := eventWord_length es
  have hn : es.length ≤ 9*w.length+3 := required_event_bound target w
  have hf : (StackLookup.field digits).length = 2*digits.length+1 := by
    generalize digits = v
    induction v with
    | nil => rfl
    | cons b bs ih => simp [StackLookup.field,ih]; omega
  change (StackLookup.field digits ++ eventWord es).length ≤ _
  simp only [List.length_append,hf]
  omega

theorem scheduler_wire_poly (target : Bool) (w : Word) :
    ∃ b : Bool, (b = true ↔ RawReadTwoLanguage (bit target) w) ∧
      ∃ t ≤ (24*2360^2)*(w.length+2)^2,
        (solveEventWord target).Runs (requiredIntermediate target w) t [b] := by
  obtain ⟨b,hb,t,ht,hr⟩ := scheduler_wire_solves target w
  have h := scheduler_wire_length target w
  have h' : (requiredIntermediate target w).length+2 ≤ 2360*(w.length+2) := by omega
  have hm := Nat.mul_le_mul_left 24 (Nat.pow_le_pow_left h' 2)
  have eq : 24*(2360*(w.length+2))^2 = (24*2360^2)*(w.length+2)^2 := by ring
  rw [eq] at hm
  exact ⟨b,hb,t,ht.trans hm,hr⟩

#print axioms scheduler_wire_length
#print axioms scheduler_wire_poly
end WidthPaper.ReadTwo.Complete
