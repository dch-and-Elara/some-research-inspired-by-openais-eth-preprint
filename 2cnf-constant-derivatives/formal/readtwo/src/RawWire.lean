import ConcreteEvent

namespace WidthPaper.ReadTwo.Complete

set_option autoImplicit false
set_option maxHeartbeats 4000000

/-- Executable reference for the bytes the physical front end must write. -/
def rawWire (target : Bool) (w : Word) : Word :=
  match readNumbers w with
  | none => Budget.input (StackHeader.payload 0) []
  | some (n,k,cs) =>
    if numReadTwo cs then
      if !target && decide (lastCount (keysOf cs) < readDigits 0 n ∧ 0 < readDigits 0 k)
      then Budget.input (StackHeader.payload 1) [eventNumber (.forget 0)]
      else Budget.input k ((compileNumeric cs).map eventNumber)
    else Budget.input (StackHeader.payload 0) []

theorem rawWire_eq (target : Bool) (w : Word) : rawWire target w = requiredIntermediate target w := by
  cases e : readNumbers w with
  | none =>
    have h : ∀ x : Raw2CNF, x.word ≠ w := by
      intro x hx
      rw [← hx,readNumbers_encoded] at e
      contradiction
    unfold rawWire requiredIntermediate
    rw [e]
    cases p : readRaw2CNF w with
    | none => simp [StackDP.prepareRaw,p]
    | some q =>
      obtain ⟨x,tail⟩ := q
      cases tail with
      | nil =>
        have ex : (x.word == w) = false := beq_eq_false_iff_ne.mpr (h x)
        simp [StackDP.prepareRaw,p,ex]
      | cons b bs => simp [StackDP.prepareRaw,p]
  | some p =>
    obtain ⟨digits,budget,cs⟩ := p
    obtain ⟨x,hw,hn,hk,hc⟩ := readNumbers_exact e
    subst w digits budget cs
    have parsed : readRaw2CNF x.word = some (x,[]) := by
      simpa only [List.append_nil] using readRaw2CNF_encoded x []
    have digit (n : Nat) : readDigits 0 (StackHeader.payload n) = n := toDigits_read n
    have htwo : numReadTwo (x.clauses.map (List.map recordOf)) = hasReadTwo x := by
      apply Bool.eq_iff_iff.mpr
      exact (numReadTwo_spec x).trans (hasReadTwo_spec x).symm
    unfold rawWire requiredIntermediate
    rw [e]
    simp only [digit,htwo,lastCount_used,compileNumeric_exact]
    cases b : hasReadTwo x with
    | false => simp [StackDP.prepareRaw,parsed,b]
    | true =>
      by_cases h : (!target && decide (x.used.card < x.n ∧ 0 < x.budget)) = true
      · simp only [b,if_true,if_pos h,StackDP.prepareRaw,parsed,beq_self_eq_true,Bool.true_and,
          List.map_cons,List.map_nil,matched_concrete]
      · simp only [b,if_true,if_neg h,StackDP.prepareRaw,parsed,beq_self_eq_true,Bool.true_and]
        congr 1
        apply List.map_congr_left
        intro e _
        exact (matched_concrete e).symm

theorem backend_runs_reference (target : Bool) (w : Word) :
    ∃ b : Bool, (b = true ↔ RawReadTwoLanguage (bit target) w) ∧
      ∃ t ≤ (24*2360^2)*(w.length+2)^2, (solveEventWord target).Runs (rawWire target w) t [b] := by
  rw [rawWire_eq]
  exact scheduler_wire_poly target w

#print axioms rawWire_eq
#print axioms backend_runs_reference

end WidthPaper.ReadTwo.Complete
