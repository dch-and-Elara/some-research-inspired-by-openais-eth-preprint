import DenseUnaryOrder

set_option autoImplicit false

namespace WidthPaper.ReductionComplete.Normalize

open ReadTwo FinalHard.Blocks

def signedOrdinal (sign : Bool) (n : Nat) : Int :=
  if sign then (n : Int)+1 else -((n : Int)+1)

private def leftPositive (v : Tops 12) : Bool := v 6 == some true
private def rightPositive (v : Tops 12) : Bool := v 8 == some true

/-- Physical one-based signed order on dense rank fields. Rank operands
are banks 3 and 4, signs are banks 6 and 8. The strict-order bit is
pushed on bank 12 without changing the fields. -/
def compareSignedOrdinal : Block 12 :=
  Block.test leftPositive
    (Block.test rightPositive
      (compareUnaryAt 3 4 (by decide) (by decide) (by decide))
      (changeOne 12 (.push false)))
    (Block.test rightPositive
      (changeOne 12 (.push true))
      (compareUnaryAt 4 3 (by decide) (by decide) (by decide)))

theorem compareSignedOrdinal_runs (s : Store 12) (a b : Nat) (p q : Bool)
    (left : s 3 = marks a) (right : s 4 = marks b) (lp : s 6 = [p]) (rq : s 8 = [q])
    (h₁ : s 10 = []) (h₂ : s 11 = []) :
    ∃ t ≤ 2*min a b+15,
      compareSignedOrdinal.Run s t (put s 12 (decide (signedOrdinal p a < signedOrdinal q b)::s 12)) := by
  have xp : leftPositive (tops s) = p := by simp [leftPositive,tops,lp]
  have xq : rightPositive (tops s) = q := by simp [rightPositive,tops,rq]
  cases p <;> cases q
  · obtain ⟨t,ht,r⟩ := compareUnaryAt_runs 4 3 (by decide) (by decide) (by decide) s b a right left h₁ h₂
    have p : decide (signedOrdinal false a < signedOrdinal false b) = decide (b<a) := by
      simp only [signedOrdinal,Bool.false_eq_true,if_false]
      apply Bool.eq_iff_iff.mpr
      simp only [decide_eq_true_eq]
      omega
    rw [min_comm] at ht
    refine ⟨t+1+1,by omega,?_⟩
    rw [p]
    exact Block.test_no xp (Block.test_no xq r)
  · have r := changeOne_run 12 (.push true) s
    have p : decide (signedOrdinal false a < signedOrdinal true b) = true := by
      apply decide_eq_true
      simp only [signedOrdinal,Bool.false_eq_true,if_false,if_true]
      omega
    refine ⟨4,by omega,?_⟩
    rw [p]
    exact Block.test_no xp (Block.test_yes xq r)
  · have r := changeOne_run 12 (.push false) s
    have p : decide (signedOrdinal true a < signedOrdinal false b) = false := by
      apply decide_eq_false
      simp only [signedOrdinal,Bool.false_eq_true,if_false,if_true]
      omega
    refine ⟨4,by omega,?_⟩
    rw [p]
    exact Block.test_yes xp (Block.test_no xq r)
  · obtain ⟨t,ht,r⟩ := compareUnaryAt_runs 3 4 (by decide) (by decide) (by decide) s a b left right h₁ h₂
    have p : decide (signedOrdinal true a < signedOrdinal true b) = decide (a<b) := by
      simp only [signedOrdinal,if_true]
      apply Bool.eq_iff_iff.mpr
      simp only [decide_eq_true_eq]
      omega
    refine ⟨t+1+1,by omega,?_⟩
    rw [p]
    exact Block.test_yes xp (Block.test_yes xq r)

#print axioms compareSignedOrdinal_runs

end WidthPaper.ReductionComplete.Normalize

