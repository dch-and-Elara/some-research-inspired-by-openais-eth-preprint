import ScheduleTransport

set_option autoImplicit false

namespace WidthPaper.ReductionComplete.Normalize

open ReadTwo FinalHard.Blocks StackWire

private def tripleCopies : Block 12 := countInto 3 [6,7,9]

/-- Convert an ordinal to the first numeric vertex of its triangle. The
three copies are physical unary scans, with the operand restored by the caller if needed. -/
def tripleOrdinal : Block 12 :=
  tripleCopies.seq ((move 6 3).seq ((move 7 3).seq (move 9 3)))

theorem tripleOrdinal_runs (q : Store 12) (n : Nat) (v : q 3 = marks n)
    (h6 : q 6 = []) (h7 : q 7 = []) (h9 : q 9 = []) :
    tripleOrdinal.Run q (12*n+4) (put q 3 (marks (3*n))) := by
  let c := counted 3 [6,7,9] q
  have raw := countInto_run (3 : Bank 12) [6,7,9] q
  rw [v,marks_len] at raw
  have a : c 6 = marks n := by
    change counted 3 [6,7,9] q 6 = _
    rw [counted_target 3 6 [6,7,9] q (by decide) (by decide),v,marks_len,h6,List.append_nil]
  have b : c 7 = marks n := by
    change counted 3 [6,7,9] q 7 = _
    rw [counted_target 3 7 [6,7,9] q (by decide) (by decide),v,marks_len,h7,List.append_nil]
  have d : c 9 = marks n := by
    change counted 3 [6,7,9] q 9 = _
    rw [counted_target 3 9 [6,7,9] q (by decide) (by decide),v,marks_len,h9,List.append_nil]
  let c₁ := put (put c 6 []) 3 (marks n)
  let c₂ := put (put c₁ 7 []) 3 (marks (n+n))
  have R₁ := move_run (6 : Bank 12) 3 (by decide) c
  rw [a,show c 3 = [] from counted_source ..,marks_rev,marks_len,List.append_nil] at R₁
  have R₂ := move_run (7 : Bank 12) 3 (by decide) c₁
  have b₁ : c₁ 7 = marks n := (put_other _ (by decide : (7 : Bank 12) ≠ 3) _).trans
    ((put_other _ (by decide : (7 : Bank 12) ≠ 6) _).trans b)
  rw [b₁,show c₁ 3 = marks n from put_here ..,marks_len,marks_rev,marks_concat] at R₂
  have R₃ := move_run (9 : Bank 12) 3 (by decide) c₂
  have d₂ : c₂ 9 = marks n := by
    change put (put (put (put c 6 []) 3 (marks n)) 7 []) 3 (marks (n+n)) 9 = _
    simp only [put_other _ (by decide : (9 : Bank 12) ≠ 3),
      put_other _ (by decide : (9 : Bank 12) ≠ 7),put_other _ (by decide : (9 : Bank 12) ≠ 6),d]
  rw [d₂,show c₂ 3 = marks (n+n) from put_here ..,marks_len,marks_rev,marks_concat,
    show n+(n+n) = 3*n by omega] at R₃
  have e : put (put c₂ 9 []) 3 (marks (3*n)) = put q 3 (marks (3*n)) := by
    funext j
    fin_cases j <;> first | rfl | exact h6.symm | exact h7.symm | exact h9.symm
  rw [e] at R₃
  have all := Block.seq_run raw (Block.seq_run R₁ (Block.seq_run R₂ R₃))
  have time : 3*n+1+(3*n+1+(3*n+1+(3*n+1))) = 12*n+4 := by omega
  rwa [time] at all

def triangleSite : Block 12 :=
  tripleOrdinal.seq (Block.test (fun v => v 2 == some true) (changeOne 3 (.push true)) Block.skip)

theorem triangleSite_runs (q : Store 12) (n : Nat) (positive : Bool)
    (v : q 3 = marks n) (s : q 2 = [positive])
    (h6 : q 6 = []) (h7 : q 7 = []) (h9 : q 9 = []) :
    ∃ t ≤ 12*n+7, triangleSite.Run q t
      (put q 3 (marks (3*n+(if positive then 1 else 0)))) := by
  let z := put q 3 (marks (3*n))
  have head := tripleOrdinal_runs q n v h6 h7 h9
  have test : (tops z 2 == some true) = positive := by
    have h : z 2 = [positive] := (put_other _ (by decide : (2 : Bank 12) ≠ 3) _).trans s
    cases positive <;> simp [tops,h]
  cases positive
  · have thenRun := Block.test_no (cond := fun v => v 2 == some true) (yes := changeOne 3 (.push true)) test (Block.skip_run z)
    exact ⟨12*n+4+2,by omega,Block.seq_run head thenRun⟩
  · have inc := changeOne_run (3 : Bank 12) (.push true) z
    have out : put z 3 (StackOp.apply (.push true) (z 3)) = put q 3 (marks (3*n+1)) := by
      change put z 3 (true::z 3) = _
      rw [show z 3 = marks (3*n) from put_here ..,marks_cons]
      exact put_again ..
    rw [out] at inc
    have thenRun := Block.test_yes (cond := fun v => v 2 == some true) (no := Block.skip) test inc
    exact ⟨12*n+4+3,by omega,Block.seq_run head thenRun⟩

#print axioms tripleOrdinal_runs
#print axioms triangleSite_runs

end WidthPaper.ReductionComplete.Normalize
