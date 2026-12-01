import DenseGateSeed
import DenseRetainInput
import DenseRankClauseLoop

set_option autoImplicit false

namespace WidthPaper.ReductionComplete.Normalize

open ReadTwo FinalHard.Blocks StackWire

/-- Preserve the input-coordinate count while writing the constant
prefix of the target-specific numbered gate schedule. The false bit
separates the unary count from the first gate tag. -/
def attachGateSeed (zero : Bool) : Block 2 :=
  (retainInput (seedMachine zero)).seq
    ((clear 3).seq ((changeOne 1 (.push false)).seq ((move 2 3).seq (move 3 1))))

private theorem attachGateSeed_runs (zero : Bool) (input : Word) :
    ∃ t ≤ 30*input.length+113,
      (.primitive (attachGateSeed zero).machine : Program).Runs input t
        (input++false::seedWire zero) := by
  let B := attachGateSeed zero
  let q := (B.machine.initial input).stack
  obtain ⟨z,run,seed,kept⟩ := retainInput_runs (seedMachine_runs zero input)
  have r : (retainInput (seedMachine zero)).Run q
      (6*input.length+2+(2*(seedWire zero).length+1)) z := run
  have z2 : z 2 = input := kept
  have q3 : q 3 = [] := rfl
  have growth := grow_on_bank r 3
  rw [q3,List.length_nil,Nat.zero_add] at growth
  let p := put z 3 []
  let m := put p 1 (false::seedWire zero)
  let x := put (put m 2 []) 3 input.reverse
  let last := put (put x 3 []) 1 (input++false::seedWire zero)
  have clean := clear_run 3 z
  have sep := changeOne_run 1 (.push false) p
  have pm : p 1 = seedWire zero := (put_other _ (by decide : (1 : Bank 2) ≠ 3) _).trans seed
  change (changeOne 1 (.push false)).Run p 2 (put p 1 (false::p 1)) at sep
  rw [pm] at sep
  have a := move_run (k:=2) 2 3 (by decide) m
  have a₂ : m 2 = input := by
    change put (put z 3 []) 1 (false::seedWire zero) 2 = input
    rw [put_other _ (by decide : (2 : Bank 2) ≠ 1),put_other _ (by decide : (2 : Bank 2) ≠ 3),z2]
  have a₃ : m 3 = [] := by
    change put (put z 3 []) 1 (false::seedWire zero) 3 = []
    rw [put_other _ (by decide : (3 : Bank 2) ≠ 1),put_here]
  rw [a₂,a₃,List.append_nil] at a
  have b := move_run (k:=2) 3 1 (by decide) x
  have b₁ : x 1 = false::seedWire zero := by
    change put (put (put p 1 (false::seedWire zero)) 2 []) 3 input.reverse 1 = _
    rw [put_other _ (by decide : (1 : Bank 2) ≠ 3),put_other _ (by decide : (1 : Bank 2) ≠ 2),put_here]
  rw [show x 3 = input.reverse from put_here ..,List.length_reverse,List.reverse_reverse,b₁] at b
  have done := Block.seq_run r (Block.seq_run clean (Block.seq_run sep (Block.seq_run a b)))
  have sl : (seedWire zero).length ≤ 12 := by cases zero <;> decide
  let t := 6*input.length+2+(2*(seedWire zero).length+1)+
    (3*(z 3).length+1+(2+(3*input.length+1+(3*input.length+1))))
  refine ⟨t,?_,.primitive ?_⟩
  · dsimp only [t]
    omega
  · have eq : last 1 = input++false::seedWire zero := put_here ..
    exact eq ▸ done.physical

def gateSeedFromSource (zero : Bool) : Machine :=
  flatten ((Program.primitive gateInputCountMachine).then (.primitive (attachGateSeed zero).machine))

theorem gateSeedFromSource_runs (s : SAT3) (zero : Bool) :
    let L := s.word.length
    let P := 4033*L+52+(sortStepCost L L+1)*L+18*(L*(2*L+1))+(27*L+7)*(3*L)
    ∃ t ≤ 6*P+90*L+116,
      (gateSeedFromSource zero).Runs ((gateSeedFromSource zero).initial s.word) t
        (marks (CanonicalTrace.source s).n++false::seedWire zero) := by
  dsimp only
  obtain ⟨a,ha,first⟩ := gateInputCountMachine_runs s
  obtain ⟨b,hb,second⟩ := attachGateSeed_runs zero (marks (CanonicalTrace.source s).n)
  have p := Program.Runs.then (.primitive first) second
  obtain ⟨t,ht,r⟩ := flatten_runs p
  rw [marks_len] at hb
  have cap := CanonicalTrace.source_bit_bound s
  exact ⟨t,by omega,r⟩

#print axioms gateSeedFromSource_runs

end WidthPaper.ReductionComplete.Normalize

