import ProgramComplexity

namespace WidthPaper

/-- Delimit varying witness lengths inside a fixed-width tableau input.
Everything after the final one is padding. -/
def padWitness (width : Nat) (w : Word) : Word :=
  w ++ true :: List.replicate (width-w.length) false

def unpadWitness (w : Word) : Option Word :=
  match w.reverse.dropWhile (! ·) with
  | [] => none
  | _ :: rest => some rest.reverse

theorem unpadWitness_padWitness (width : Nat) (w : Word) :
    unpadWitness (padWitness width w) = some w := by
  simp [unpadWitness,padWitness,List.reverse_append,List.reverse_cons]

theorem padWitness_length {width : Nat} {w : Word} (h : w.length ≤ width) :
    (padWitness width w).length = width+1 := by
  simp [padWitness]; omega

theorem unpadWitness_length {bits w : Word} (h : unpadWitness bits = some w) :
    w.length < bits.length := by
  unfold unpadWitness at h
  have hlen : (bits.reverse.dropWhile (! ·)).length ≤ bits.length := by
    simpa only [List.length_reverse] using
      (List.length_dropWhile_le (p := (! ·)) (l := bits.reverse))
  split at h
  · contradiction
  · rename_i last rest he
    rw [he] at hlen
    obtain rfl := Option.some.inj h.symm
    simp only [List.length_cons,List.length_reverse] at *
    omega

theorem bounded_witness_iff_fixed_width (width : Nat) (P : Word → Prop) :
    (∃ w, w.length ≤ width ∧ P w) ↔
      ∃ bits, bits.length = width+1 ∧ ∃ w, unpadWitness bits = some w ∧ P w := by
  constructor
  · rintro ⟨w,hw,h⟩
    exact ⟨padWitness width w,padWitness_length hw,w,unpadWitness_padWitness width w,h⟩
  · rintro ⟨bits,hb,w,hdecode,h⟩
    exact ⟨w,by have := unpadWitness_length hdecode; omega,h⟩

def witnessCapacity (C d : Nat) (w : Word) : Nat :=
  C * (w.length + 2)^d

theorem verifier_fixed_width (p : Program) (C d : Nat) (x : Word) :
    (∃ w, w.length ≤ witnessCapacity C d x ∧ ∃ t ≤ C*((pairWord x w).length+2)^d,
      p.Runs (pairWord x w) t [true]) ↔
    ∃ bits, bits.length = witnessCapacity C d x + 1 ∧ ∃ w,
      unpadWitness bits = some w ∧ ∃ t ≤ C*((pairWord x w).length+2)^d,
        p.Runs (pairWord x w) t [true] :=
  bounded_witness_iff_fixed_width _ _

/-- Uniform tableau horizon. A verifier still has to enforce the exact
pointwise budget after decoding the witness. -/
theorem verifier_time_majorant (C d : Nat) (x w : Word)
    (h : w.length ≤ witnessCapacity C d x) :
    C*((pairWord x w).length+2)^d ≤ C*(2*x.length+3+witnessCapacity C d x)^d := by
  apply Nat.mul_le_mul_left
  apply Nat.pow_le_pow_left
  simp [pairWord]
  omega

end WidthPaper
