import ReadTwoStackDP

namespace WidthPaper.ReadTwo.StackDP

/-- The still-functional preprocessing supplying the concrete finishing
machine. The reject and unused-coordinate cases use fixed frontiers. -/
def prepareRaw (target : Bool) (w : Word) : List Event × Nat :=
  match readRaw2CNF w with
  | some (x,[]) =>
    if (x.word == w) && hasReadTwo x then
      if !target && decide (x.used.card < x.n ∧ 0 < x.budget) then ([.forget 0],1)
      else (compiledEvents x,x.budget)
    else ([],0)
  | _ => ([],0)

private theorem reject_empty (target : Bool) : executableAccept [] target 0 = false := by
  revert target
  decide

private theorem accept_unused : executableAccept [.forget 0] false 1 = true := by decide

theorem prepareRaw_equation (target : Bool) (w : Word) :
    executableAccept (prepareRaw target w).1 target (prepareRaw target w).2 =
      wordDecision target w := by
  cases he : readRaw2CNF w with
  | none => simp [prepareRaw,wordDecision,he,reject_empty]
  | some d =>
    obtain ⟨x,tail⟩ := d
    cases tail with
    | cons b bs => simp [prepareRaw,wordDecision,he,reject_empty]
    | nil =>
      simp only [prepareRaw,wordDecision,he]
      by_cases h : ((x.word == w) && hasReadTwo x) = true
      · by_cases u : (!target && decide (x.used.card < x.n ∧ 0 < x.budget)) = true
        · have hf : target = false := by
            have hu : (!target) = true ∧ decide (x.used.card < x.n ∧ 0 < x.budget) = true :=
              by simpa only [Bool.and_eq_true] using u
            cases target <;> simp_all
          simp only [if_pos h,if_pos u]
          have a : executableAccept [.forget 0] target 1 = true := hf ▸ accept_unused
          simp only [h,Bool.true_and,rawDecision,if_pos u,a]
        · simp only [if_pos h,if_neg u]
          simp only [h,Bool.true_and,rawDecision,if_neg u]
      · simp only [if_neg h]
        simp only [reject_empty,Bool.eq_false_of_not_eq_true h,Bool.false_and]

theorem prepareRaw_events (target : Bool) (w : Word) :
    (prepareRaw target w).1.length ≤ 9*w.length+3 := by
  cases he : readRaw2CNF w with
  | none => simp [prepareRaw,he]
  | some d =>
    obtain ⟨x,tail⟩ := d
    cases tail with
    | cons b bs => simp [prepareRaw,he]
    | nil =>
      simp only [prepareRaw,he]
      by_cases h : ((x.word == w) && hasReadTwo x) = true
      · have hh : (x.word == w) = true ∧ hasReadTwo x = true :=
          by simpa only [Bool.and_eq_true] using h
        have hx : x.word = w := beq_iff_eq.mp hh.1
        by_cases u : (!target && decide (x.used.card < x.n ∧ 0 < x.budget)) = true
        · rw [if_pos h,if_pos u]
          change 1 ≤ 9*w.length+3
          omega
        · rw [if_pos h,if_neg u]
          simpa only [compiledEvents,hx] using rawEncodedEvents_length x
      · rw [if_neg h]
        change 0 ≤ 9*w.length+3
        omega

def finishInput (target : Bool) (w : Word) : Word :=
  framed (prepareRaw target w).1 target (prepareRaw target w).2

/-- Semantic endpoint for both targets, with a physical lookup-and-compare
run on the prepared frontier image. -/
theorem finishes_raw (target : Bool) (w : Word) :
    ∃ steps ≤ (9*(2000*(frontierLimit+1)+100)+ (2000*(frontierLimit+1)+100))*(w.length+2),
      StackFinish.program.Runs (finishInput target w) steps [wordDecision target w] := by
  let r := prepareRaw target w
  let C := 2000*(frontierLimit+1)+100
  obtain ⟨t,ht,hr⟩ := program_runs r.1 target r.2
  have hrlen := prepareRaw_events target w
  have hscale : r.1.length+2 ≤ 10*(w.length+2) := by
    change r.1.length ≤ 9*w.length+3 at hrlen
    omega
  have hcap := ht.trans (Nat.mul_le_mul_left C hscale)
  refine ⟨t, ?_, ?_⟩
  · convert hcap using 1
    ring
  · rw [prepareRaw_equation target w] at hr
    exact hr

theorem finishes_raw_one_bit (target : Bool) (w : Word) :
    ∃ b : Bool, (b = true ↔ RawReadTwoLanguage (bit target) w) ∧
      ∃ steps ≤ (9*(2000*(frontierLimit+1)+100)+ (2000*(frontierLimit+1)+100))*(w.length+2),
        StackFinish.program.Runs (finishInput target w) steps [b] :=
  ⟨wordDecision target w,wordDecision_spec target w,finishes_raw target w⟩

#print axioms prepareRaw_equation
#print axioms finishes_raw_one_bit

end WidthPaper.ReadTwo.StackDP

