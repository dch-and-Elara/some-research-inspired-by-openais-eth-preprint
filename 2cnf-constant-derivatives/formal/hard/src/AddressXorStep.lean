import AddressGateEquality

set_option autoImplicit false

namespace WidthPaper.ReductionComplete.Normalize

open ReadTwo FinalHard.Blocks CNFCompiler

def addressXorInput (out : Word) (pin fresh old equal : Nat) : Store 12 :=
  put (addressGateState [] out pin fresh equal) 0 (marks old)

/-- Update the exclusion accumulator using a just-emitted address test.
The fresh gate number becomes the new accumulator. -/
def emitAddressXor : Block 12 :=
  (assignBank 0 3 10).seq ((assignBank 6 4 10).seq
    ((appendGateAndCapture .xor).seq ((assignBank 2 6 10).seq
      ((clear 0).seq ((clear 2).seq ((clear 3).seq (clear 4)))))))

theorem emitAddressXor_runs (out : Word) (pin fresh old equal : Nat) :
    ∃ t ≤ 50*(fresh+old+equal+1),
      emitAddressXor.Run (addressXorInput out pin fresh old equal) t
        (addressGateState [] ((numberedGateWord (.xor old equal)).reverse++out)
          pin (fresh+1) fresh) := by
  let s := addressXorInput out pin fresh old equal
  let a := put s 3 (marks old)
  let b := put a 4 (marks equal)
  have first := assignBank_runs 0 3 10 (by decide) (by decide) (by decide) s rfl
  simp only [show s 0 = marks old from rfl,show s 3 = [] from rfl,marks_len,List.length_nil] at first
  have second := assignBank_runs 6 4 10 (by decide) (by decide) (by decide) a rfl
  simp only [show a 6 = marks equal from rfl,show a 4 = [] from rfl,marks_len,List.length_nil] at second
  obtain ⟨v,hv,gate⟩ := appendGateAndCapture_runs .xor b old equal fresh rfl rfl rfl rfl rfl
  let c := put (put (put b 2 (marks fresh)) 8 ((numberedGateWord (.xor old equal)).reverse++out))
    5 (marks (fresh+1))
  have moveResult := assignBank_runs 2 6 10 (by decide) (by decide) (by decide) c rfl
  rw [show c 2 = marks fresh from rfl,show c 6 = marks equal from rfl,marks_len,marks_len] at moveResult
  let d := put c 6 (marks fresh)
  let e := put d 0 []
  let f := put e 2 []
  let g := put f 3 []
  have zero₀ := clear_run (k:=12) 0 d
  have zero₂ := clear_run (k:=12) 2 e
  have zero₃ := clear_run (k:=12) 3 f
  have zero₄ := clear_run (k:=12) 4 g
  rw [show d 0 = marks old from rfl,marks_len] at zero₀
  rw [show e 2 = marks fresh from rfl,marks_len] at zero₂
  rw [show f 3 = marks old from rfl,marks_len] at zero₃
  rw [show g 4 = marks equal from rfl,marks_len] at zero₄
  have output : put g 4 [] = addressGateState []
      ((numberedGateWord (.xor old equal)).reverse++out) pin (fresh+1) fresh := by
    funext j
    fin_cases j <;> rfl
  rw [output] at zero₄
  have all := Block.seq_run first (Block.seq_run second (Block.seq_run gate (Block.seq_run moveResult
    (Block.seq_run zero₀ (Block.seq_run zero₂ (Block.seq_run zero₃ zero₄))))))
  change v ≤ 3*([] : Word).length+6*fresh+8*(old+equal)+20 at hv
  simp only [List.length_nil] at hv
  exact ⟨_,by omega,all⟩

#print axioms emitAddressXor_runs

end WidthPaper.ReductionComplete.Normalize

