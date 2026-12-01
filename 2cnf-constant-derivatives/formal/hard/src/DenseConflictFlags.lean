import DenseClauseConflict

set_option autoImplicit false

namespace WidthPaper.ReductionComplete.Normalize

open FinalHard.Blocks ReadTwo

def anyFlag : Block 12 := scan 1 (· == some false) (fun _ => none)

theorem anyFlag_runs (s : Store 12) (bits : Word) (e : s 1 = bits) :
    ∃ t ≤ 3*bits.length+1, ∃ out, anyFlag.Run s t out ∧
      (tops out 1 == some true) = bits.any id ∧
      ∀ j : Bank 12, j ≠ 1 → out j = s j := by
  let f : Option Bool → Bool := (· == some false)
  let gone := bits.takeWhile (· == false)
  let rest := bits.dropWhile (· == false)
  have parts : gone++rest = bits := List.takeWhile_append_dropWhile
  have pass : ∀ b ∈ gone, f (some b) = true := by
    intro b h
    have val := List.all_eq_true.mp (List.all_takeWhile (l := bits) (p := (· == false))) b h
    simpa [f] using val
  have stop : f rest.head? = false := by
    cases h : rest.head? with
    | none => rfl
    | some b =>
      have val := List.head?_dropWhile_not (· == false) bits
      rw [show (bits.dropWhile (· == false)).head? = some b from h] at val
      exact val
  let after := scanned 1 (fun _ => none) s gone rest
  have run := scan_run 1 f (fun _ => none) s gone rest (e.trans parts.symm) pass stop
  have len : gone.length ≤ bits.length := by
    have h := congrArg List.length parts
    simp only [List.length_append] at h
    omega
  refine ⟨_,Nat.add_le_add_right (Nat.mul_le_mul_left 3 len) 1,after,run,?_,?_⟩
  · change ((after 1).head? == some true) = _
    rw [show after 1 = rest from scanned_source ..]
    have general (xs : Word) : ((xs.dropWhile (· == false)).head? == some true) = xs.any id := by
      induction xs with
      | nil => rfl
      | cons b bs ih =>
        cases b
        · rw [List.dropWhile_cons_of_pos (by rfl)]
          exact ih
        · rw [List.dropWhile_cons_of_neg (by decide)]
          rfl
    exact general bits
  · intro j hj
    exact scanned_other _ _ hj _ _ _ _

#print axioms anyFlag_runs

end WidthPaper.ReductionComplete.Normalize

