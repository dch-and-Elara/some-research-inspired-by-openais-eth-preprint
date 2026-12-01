import NormalRun

namespace WidthPaper.ReadTwo.Complete.PhysicalScheduler
set_option autoImplicit false

def totalFactor := normalFactor+24*2360^2+1

private theorem quadratic_to_front (w : Word) {t : Nat} (h : t ≤ 300*(w.length+2)^2) :
    t ≤ normalFactor*(w.length+2)^3 := by
  exact h.trans (Nat.mul_le_mul (by unfold normalFactor; omega) (Nat.pow_le_pow_right (by omega) (by decide)))

private theorem finish_answer (target : Bool) (w : Word)
    (f : ∃ a ≤ normalFactor*(w.length+2)^3, (front target).Runs w a (rawWire target w)) :
    ∃ b : Bool, (b = true ↔ RawReadTwoLanguage (bit target) w) ∧
      ∃ t ≤ totalFactor*(w.length+2)^3, (solver target).Runs w t [b] := by
  obtain ⟨a,ha,hfront⟩ := f
  obtain ⟨b,hb,t,ht,hback⟩ := backend_runs_reference target w
  have grow := ht.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (show 0 < w.length+2 by omega)
    (show 2 ≤ 3 by decide)))
  have one : 1 ≤ (w.length+2)^3 := Nat.one_le_pow _ _ (by omega)
  refine ⟨b,hb,a+1+t,?_,.then hfront hback⟩
  simp only [totalFactor,Nat.add_mul,Nat.one_mul]
  omega

/-- The concrete program selected by a single target bit starts from the original input
alone. The cost is the clock of that same run, including all preprocessing and DP. -/
theorem raw_solver (target : Bool) (w : Word) :
    ∃ b : Bool, (b = true ↔ RawReadTwoLanguage (bit target) w) ∧
      ∃ t ≤ totalFactor*(w.length+2)^3, (solver target).Runs w t [b] := by
  cases decode : readNumbers w with
  | none =>
    obtain ⟨t,ht,frontRun⟩ := reject_wire target w decode
    have pos : 1 ≤ (w.length+2)^2 := Nat.one_le_pow _ _ (by omega)
    exact finish_answer target w ⟨t,quadratic_to_front w (by omega),frontRun⟩
  | some p =>
    obtain ⟨n,k,cs⟩ := p
    obtain ⟨x,rfl,_,_,_⟩ := readNumbers_exact decode
    by_cases two : x.ReadTwo
    · cases flag : !target && decide (x.used.card < x.n ∧ 0 < x.budget) with
      | false => exact finish_answer target x.word (normal_run target x two flag)
      | true =>
        have ⟨eq,unused,positive⟩ : target = false ∧ x.used.card < x.n ∧ 0 < x.budget := by simpa using flag
        subst target
        obtain ⟨t,ht,run⟩ := shortcut_run x two unused positive
        exact finish_answer false x.word ⟨t,quadratic_to_front x.word ht,run⟩
    · obtain ⟨t,ht,run⟩ := reject_overread target x two
      have rej : ¬ RawReadTwoLanguage (bit target) x.word := by
        rintro ⟨y,same,hy,_⟩
        exact two (Raw2CNF.word_injective same ▸ hy)
      have coeff : 24*2360^2+200 ≤ totalFactor := by unfold totalFactor normalFactor; omega
      have lim := Nat.mul_le_mul coeff (Nat.pow_le_pow_right (show 0 < x.word.length+2 by omega) (show 2 ≤ 3 by decide))
      exact ⟨false,by simp [rej],t,ht.trans lim,run⟩

theorem raw_polynomial_endpoint : RawPolynomialEndpoint := ⟨solver,totalFactor,3,raw_solver⟩

#check raw_solver
#check raw_polynomial_endpoint
#print axioms raw_solver
#print axioms raw_polynomial_endpoint
end WidthPaper.ReadTwo.Complete.PhysicalScheduler
