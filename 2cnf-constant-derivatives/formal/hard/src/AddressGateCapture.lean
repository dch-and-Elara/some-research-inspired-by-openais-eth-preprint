import AddressGateWriter

set_option autoImplicit false

namespace WidthPaper.ReductionComplete.Normalize

open ReadTwo FinalHard.Blocks StackWire

/-- Capture the current physical gate number before emission. The
result slot holds the actual ordinal used by later gate records. -/
def appendGateAndCapture (op : GateOpcode) : Block 12 :=
  (clear 2).seq ((copyForward 5 2 9).seq (appendNumberedGate op))

theorem appendGateAndCapture_runs (op : GateOpcode) (s : Store 12) (a b fresh : Nat)
    (arg₁ : s 3 = marks a) (arg₂ : s 4 = marks b) (counter : s 5 = marks fresh)
    (z₇ : s 7 = []) (z₉ : s 9 = []) :
    ∃ t ≤ 3*(s 2).length+6*fresh+8*(a+b)+20,
      (appendGateAndCapture op).Run s t
        (put (put (put s 2 (marks fresh)) 8
            ((numberedGateWord (applyOpcode op a b)).reverse++s 8)) 5 (marks (fresh+1))) := by
  let m := put s 2 []
  let p := put s 2 (marks fresh)
  have clean := clear_run (k:=12) 2 s
  have copy := copyForward_runs (5 : Bank 12) 2 9 (by decide) (by decide) (by decide) m z₉
  have e5 : m 5 = marks fresh := (put_other _ (by decide : (5 : Bank 12) ≠ 2) _).trans counter
  have next : put m 2 (marks fresh) = p := put_again ..
  rw [e5,marks_len,show m 2 = [] from put_here ..,List.append_nil,next] at copy
  obtain ⟨u,hu,write⟩ := appendNumberedGate_runs op p a b fresh
    ((put_other _ (by decide : (3 : Bank 12) ≠ 2) _).trans arg₁)
    ((put_other _ (by decide : (4 : Bank 12) ≠ 2) _).trans arg₂)
    ((put_other _ (by decide : (5 : Bank 12) ≠ 2) _).trans counter) z₇ z₉
  have p8 : p 8 = s 8 := rfl
  rw [p8] at write
  exact ⟨3*(s 2).length+1+(6*fresh+2+u),by omega,Block.seq_run clean (Block.seq_run copy write)⟩

#print axioms appendGateAndCapture_runs

end WidthPaper.ReductionComplete.Normalize

