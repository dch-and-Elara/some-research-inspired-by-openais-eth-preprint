import DenseUnaryOrder

set_option autoImplicit false

namespace WidthPaper.ReductionComplete.Normalize

open FinalHard.Blocks ReadTwo

private def yesFlag : Tops 12 → Bool := fun v => v 12 == some true

private def replaceFlag (b : Bool) : Block 12 :=
  (changeOne 12 .pop).seq (changeOne 12 (.push b))

private theorem replaceFlag_runs (s : Store 12) (a b : Bool) (tail : Word)
    (h : s 12 = a::tail) :
    (replaceFlag b).Run s 4 (put s 12 (b::tail)) := by
  have A := changeOne_run (12 : Bank 12) .pop s
  simp only [h,StackOp.apply,List.tail_cons] at A
  have B := changeOne_run (12 : Bank 12) (.push b) (put s 12 tail)
  simp only [put_here,StackOp.apply] at B
  have eq : put (put s 12 tail) 12 (b::tail) = put s 12 (b::tail) := by
    funext j
    by_cases h : j = 12 <;> simp [put,h]
  rw [eq] at B
  exact Block.seq_run A B

private theorem readFlag (s : Store 12) (b : Bool) :
    yesFlag (tops (put s 12 (b::s 12))) = b := by
  change ((put s 12 (b::s 12) 12).head? == some true) = b
  rw [put_here]
  cases b <;> rfl

private def popFlag : Block 12 := changeOne 12 .pop

private theorem popFlag_runs (s : Store 12) (b : Bool) :
    popFlag.Run (put s 12 (b::s 12)) 2 s := by
  have r := changeOne_run (12 : Bank 12) .pop (put s 12 (b::s 12))
  simp only [put_here,StackOp.apply,List.tail_cons] at r
  have e : put (put s 12 (b::s 12)) 12 (s 12) = s := by
    funext j
    by_cases h : j = 12 <;> simp [put,h]
  rwa [e] at r

/-- Test equality on two unary ordinals and push the result without
changing either numeral. Both comparisons use the original primitive
stack machine and restore their work banks. -/
def unaryEqualAt (a b : Bank 12) (ha : a.val ∈ ([3,4,5] : List Nat))
    (hb : b.val ∈ ([3,4,5] : List Nat)) (ne : a ≠ b) : Block 12 :=
  (compareUnaryAt a b ha hb ne).seq
    (Block.test yesFlag (replaceFlag false) (popFlag.seq
      ((compareUnaryAt b a hb ha ne.symm).seq
        (Block.test yesFlag (replaceFlag false) (replaceFlag true)))))

theorem unaryEqualAt_runs (a b : Bank 12) (ha : a.val ∈ ([3,4,5] : List Nat))
    (hb : b.val ∈ ([3,4,5] : List Nat)) (ne : a ≠ b)
    (s : Store 12) (m n : Nat) (x : s a = marks m) (y : s b = marks n)
    (h₁ : s 10 = []) (h₂ : s 11 = []) :
    ∃ t ≤ 4*min m n+34,
      (unaryEqualAt a b ha hb ne).Run s t (put s 12 (decide (m = n)::s 12)) := by
  let second := compareUnaryAt b a hb ha ne.symm
  obtain ⟨u,hu,A⟩ := compareUnaryAt_runs a b ha hb ne s m n x y h₁ h₂
  obtain ⟨v,hv,B⟩ := compareUnaryAt_runs b a hb ha ne.symm s n m y x h₁ h₂
  rw [Nat.min_comm n m] at hv
  by_cases h : m < n
  · rw [decide_eq_true h] at A
    have yes := (readFlag s true)
    have failEq : decide (m = n) = false := decide_eq_false (Nat.ne_of_lt h)
    have replace := replaceFlag_runs (put s 12 (true::s 12)) true false (s 12) (put_here ..)
    have fmt : put (put s 12 (true::s 12)) 12 (false::s 12) = put s 12 (false::s 12) := by
      funext j
      by_cases e : j = 12 <;> simp [put,e]
    rw [fmt] at replace
    have actual := Block.test_yes (no := popFlag.seq
      (second.seq (Block.test yesFlag (replaceFlag false) (replaceFlag true)))) yes replace
    rw [failEq]
    exact ⟨u+5,by omega,Block.seq_run A actual⟩
  · rw [decide_eq_false h] at A
    let z := decide (n < m)
    have boolEq : (!z) = decide (m = n) := by
      dsimp only [z]
      by_cases p : n < m
      · simp [p,Nat.ne_of_gt p]
      · have q : m = n := by omega
        simp [q]
    have final : (Block.test yesFlag (replaceFlag false) (replaceFlag true)).Run
        (put s 12 (z::s 12)) 5 (put s 12 ((!z)::s 12)) := by
      have read := readFlag s z
      have replace := replaceFlag_runs (put s 12 (z::s 12)) z (!z) (s 12) (put_here ..)
      have fmt : put (put s 12 (z::s 12)) 12 ((!z)::s 12) = put s 12 ((!z)::s 12) := by
        funext j
        by_cases e : j = 12 <;> simp [put,e]
      rw [fmt] at replace
      cases hz : z <;> rw [hz] at read replace
      · exact Block.test_no read replace
      · exact Block.test_yes read replace
    rw [boolEq] at final
    have no := Block.test_no (yes := replaceFlag false) (readFlag s false)
      (Block.seq_run (popFlag_runs s false) (Block.seq_run B final))
    exact ⟨u+(2+(v+5)+1),by omega,Block.seq_run A no⟩

#print axioms unaryEqualAt_runs

end WidthPaper.ReductionComplete.Normalize

