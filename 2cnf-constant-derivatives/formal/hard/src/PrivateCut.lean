import PrivateLifetime

open CNFCompiler CNFTrace

namespace WidthPaper.FinalEmitter

/-- The output pin is a genuine future use, including after the last gate. -/
def privateNeeded {I : Type} (t : Table I) (pin : List Nat) : List Nat :=
  t.flatMap privateUses ++ pin

theorem PrivateRun.earlier_needed {I : Type} {cap i : Nat} {a b : List Nat} {t : Table I}
    (h : PrivateRun cap i a t b) {v : Nat} (hv : v < i) (hu : v ∈ privateNeeded t b) :
    v ∈ a := by
  induction h with
  | stop h => exact h (by simpa [privateNeeded] using hu)
  | @step j a g tail b keep old used small later ih =>
    simp only [privateNeeded,List.flatMap_cons,List.append_assoc,List.mem_append] at hu
    apply old
    rcases hu with hm | hm
    · exact used hm
    · have hx := ih (by omega) (by simpa only [privateNeeded,List.mem_append] using hm)
      exact (List.mem_cons.mp hx).resolve_left (by omega)

/-- At cut j the certificate contains all previously produced registers with
a current or future operand use (or a final pin use), and the fresh output. -/
theorem PrivateRun.cut_certificate {I : Type} {cap i : Nat} {a b : List Nat} {t : Table I}
    (h : PrivateRun cap i a t b) (j : Nat) (hj : j < t.length) :
    ∃ live : List Nat, live.length ≤ cap ∧
      ∀ v, v ≤ i+j → (v = i+j ∨ v ∈ privateNeeded (t.drop j) b) → v ∈ live := by
  induction h generalizing j with
  | stop h => simp at hj
  | @step i a g tail b keep old used small later ih =>
    cases j with
    | zero =>
      refine ⟨i::keep, by simpa only [List.length_cons] using small, ?_⟩
      intro v hv hu
      simp only [Nat.add_zero] at hv hu
      by_cases he : v = i
      · simp [he]
      · apply List.mem_cons_of_mem
        rcases hu.resolve_left he with hm
        simp only [List.drop_zero,privateNeeded,List.flatMap_cons,List.append_assoc,List.mem_append] at hm
        rcases hm with hm | hm
        · exact used hm
        · have hx := later.earlier_needed (v := v) (by omega)
            (by simpa only [privateNeeded,List.mem_append] using hm)
          exact (List.mem_cons.mp hx).resolve_left he
    | succ j =>
      obtain ⟨live,hl,hh⟩ := ih j (by simpa using hj)
      refine ⟨live,hl,?_⟩
      intro v hv hu
      have he : i + 1+j = i+(j+1) := by omega
      apply hh v (by simpa only [he] using hv)
      simpa only [he,List.drop_succ_cons] using hu

end WidthPaper.FinalEmitter
