import DenseNormalizeCompare

set_option autoImplicit false

namespace WidthPaper.ReductionComplete.Normalize

open ReadTwo FinalHard.Blocks

private theorem read_marks (n : Nat) : readDigits 0 (marks n) = 2^n-1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [← marks_cons,StackCanonical.readDigits_cons,marks_len,ih,pow_succ]
    have hp : 0 < (2 : Nat)^n := pow_pos (by decide) _
    change 1*2^n+(2^n-1) = 2^n*2-1
    simp only [Nat.one_mul]
    omega

private theorem canonical_mark_payload (n : Nat) :
    StackHeader.payload (2^(n+1)-1) = true::marks n := by
  have ok : StackCanonical.canonical (true::marks n) = true := rfl
  have h := (StackCanonical.canonical_payload_iff _).mp ok
  rw [marks_cons,read_marks] at h
  exact h.symm

/-- Compare unary dense ordinal fields using the verified restoring
binary comparator. A leading marker makes the empty ordinal canonical.
The exponential expression is used only in the mathematical proof of
the comparison, and the machine stores only the input marks. -/
def compareUnaryAt (a b : Bank 12) (ha : a.val ∈ ([3,4,5] : List Nat))
    (hb : b.val ∈ ([3,4,5] : List Nat)) (different : a ≠ b) : Block 12 :=
  (changeOne a (.push true)).seq
    ((changeOne b (.push true)).seq
      ((compareAt a b ha hb different).seq
        ((changeOne a .pop).seq (changeOne b .pop))))

theorem compareUnaryAt_runs (a b : Bank 12) (ha : a.val ∈ ([3,4,5] : List Nat))
    (hb : b.val ∈ ([3,4,5] : List Nat)) (different : a ≠ b)
    (s : Store 12) (m n : Nat) (x : s a = marks m) (y : s b = marks n)
    (h₁ : s 10 = []) (h₂ : s 11 = []) :
    ∃ t ≤ 2*min m n+13,
      (compareUnaryAt a b ha hb different).Run s t (put s 12 (decide (m < n)::s 12)) := by
  have A : a = 3 ∨ a = 4 ∨ a = 5 := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with h | h | h
    · exact Or.inl (Fin.ext h)
    · exact Or.inr (Or.inl (Fin.ext h))
    · exact Or.inr (Or.inr (Fin.ext h))
  have B : b = 3 ∨ b = 4 ∨ b = 5 := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with h | h | h
    · exact Or.inl (Fin.ext h)
    · exact Or.inr (Or.inl (Fin.ext h))
    · exact Or.inr (Or.inr (Fin.ext h))
  let s₁ := put s a (true::marks m)
  let s₂ := put s₁ b (true::marks n)
  have first := changeOne_run a (.push true) s
  have first' : (changeOne a (.push true)).Run s 2 s₁ := by simpa only [StackOp.apply,x] using first
  have second := changeOne_run b (.push true) s₁
  have sy : s₁ b = marks n := (put_other _ different.symm _).trans y
  have second' : (changeOne b (.push true)).Run s₁ 2 s₂ := by
    simpa only [StackOp.apply,sy] using second
  have aa : s₂ a = StackHeader.payload (2^(m+1)-1) := by
    change put (put s a (true::marks m)) b (true::marks n) a = _
    rw [canonical_mark_payload,put_other _ different,put_here]
  have bb : s₂ b = StackHeader.payload (2^(n+1)-1) := by
    change put s₁ b (true::marks n) b = _
    rw [canonical_mark_payload,put_here]
  have z₁ : s₂ 10 = [] := by
    rcases A with rfl | rfl | rfl <;> rcases B with rfl | rfl | rfl <;> exact h₁
  have z₂ : s₂ 11 = [] := by
    rcases A with rfl | rfl | rfl <;> rcases B with rfl | rfl | rfl <;> exact h₂
  obtain ⟨u,hu,cmp⟩ := compareAt_runs a b ha hb different s₂ (2^(m+1)-1) (2^(n+1)-1) aa bb z₁ z₂
  have plus : (2 : Nat)^(m+1)-1 < 2^(n+1)-1 ↔ m < n := by
    have pm : 0 < (2 : Nat)^(m+1) := pow_pos (by decide) _
    have pn : 0 < (2 : Nat)^(n+1) := pow_pos (by decide) _
    constructor
    · intro h
      by_contra e
      have q := Nat.pow_le_pow_right (show 0 < 2 by decide) (show n+1 ≤ m+1 by omega)
      omega
    · intro h
      have q := Nat.pow_lt_pow_right (show 1 < 2 by decide) (show m+1 < n+1 by omega)
      omega
  have eflag : decide ((2 : Nat)^(m+1)-1 < 2^(n+1)-1) = decide (m < n) := by simp [plus]
  rw [eflag] at cmp
  let mid := put s₂ 12 (decide (m<n)::s₂ 12)
  let endA := put mid a (marks m)
  have ra : mid a = true::marks m := by
    rcases A with rfl | rfl | rfl <;> rcases B with rfl | rfl | rfl <;> first | contradiction | rfl
  have rb : endA b = true::marks n := by
    rcases A with rfl | rfl | rfl <;> rcases B with rfl | rfl | rfl <;> first | contradiction | rfl
  have popA : (changeOne a .pop).Run mid 2 endA := by
    have r := changeOne_run a .pop mid
    simpa only [ra,StackOp.apply,List.tail_cons] using r
  have popB := changeOne_run b .pop endA
  rw [rb] at popB
  have final : put endA b (marks n) = put s 12 (decide (m<n)::s 12) := by
    funext i
    rcases A with rfl | rfl | rfl <;> rcases B with rfl | rfl | rfl <;>
      fin_cases i <;> first | contradiction | rfl | exact x.symm | exact y.symm
  change (changeOne b .pop).Run endA 2 (put endA b (marks n)) at popB
  rw [final] at popB
  refine ⟨2+(2+(u+(2+2))),?_,Block.seq_run first' (Block.seq_run second'
    (Block.seq_run cmp (Block.seq_run popA popB)))⟩
  rw [aa,bb,canonical_mark_payload,canonical_mark_payload,List.length_cons,List.length_cons,marks_len,marks_len] at hu
  have bound : min (m+1) (n+1) = min m n+1 := by omega
  rw [bound] at hu
  omega

#print axioms compareUnaryAt_runs

end WidthPaper.ReductionComplete.Normalize

