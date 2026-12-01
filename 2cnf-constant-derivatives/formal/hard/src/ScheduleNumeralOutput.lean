import ScheduleTransport
import UnaryField

set_option autoImplicit false

namespace WidthPaper.ReductionComplete.Normalize

open ReadTwo FinalHard.Blocks StackWire

/-- The two presentations have the same transition function and work
banks. This bridge retains the entire final bank state of a machine call. -/
def numericMachineBlock (m : Machine) : Block m.work :=
  ⟨m.states,m.start,m.action⟩

theorem numericMachineBlock_exec {m : Machine} {s : Frame m} {n : Nat} {w : Word}
    (h : m.Runs s n w) :
    ∃ z, (numericMachineBlock m).Exec s.state s.stack n z ∧ z 1 = w := by
  induction h with
  | halt stop =>
    exact ⟨_,Block.Exec.done stop,rfl⟩
  | next step later ih =>
    obtain ⟨z,exec,out⟩ := ih
    exact ⟨z,Block.Exec.step step exec,out⟩

def numeralOutputBlock : Block FinalHard.unaryField.work :=
  numericMachineBlock FinalHard.unaryField

theorem numeralOutputBlock_runs (n : Nat) :
    ∃ t ≤ 8*(n+1)^2+2, ∃ z,
      numeralOutputBlock.Run (FinalHard.unaryField.initial (marks n)).stack t z ∧
        z 1 = (Emitter.natField n).wire := by
  obtain ⟨t,ht,run⟩ := FinalHard.unaryField_run n
  cases run with
  | primitive run =>
    obtain ⟨z,exec,out⟩ := numericMachineBlock_exec run
    exact ⟨t,ht,z,exec,out⟩

/-- Load an existing unary register into the reusable binary-field writer
and append the field to a physical buffer in reverse order. Its cost
contains the real conversion time of the locked writer. -/
def appendNumeralField {d : Nat} (src dst : Bank d) : Block (d+FinalHard.unaryField.work+2) :=
  let l := firstBanks d FinalHard.unaryField.work
  let r := nextBanks d FinalHard.unaryField.work
  (copyForward (l src) (r 0) (r 1)).seq
    ((liftBlock r numeralOutputBlock).seq ((move (r 1) (l dst)).seq (liftBlock r blankBanks)))

theorem appendNumeralField_runs {d : Nat} (s : Store d) (src dst : Bank d) (n : Nat)
    (value : s src = marks n) :
    ∃ t ≤ 18*n+16*(8*(n+1)^2+2)+8,
      (appendNumeralField src dst).Run (twoStores s (fun _ : Bank FinalHard.unaryField.work => [])) t
        (twoStores (put s dst ((Emitter.natField n).wire.reverse++s dst)) (fun _ => [])) := by
  let l := firstBanks d FinalHard.unaryField.work
  let r := nextBanks d FinalHard.unaryField.work
  let blank : Store FinalHard.unaryField.work := fun _ => []
  let init := (FinalHard.unaryField.initial (marks n)).stack
  let field := (Emitter.natField n).wire
  have ne : r 0 ≠ r 1 := fun e => (by decide : (0 : Bank FinalHard.unaryField.work) ≠ 1) (r.injective e)
  have a := copyForward_runs (l src) (r 0) (r 1) (bank_groups_disjoint _ _) (bank_groups_disjoint _ _)
    ne (twoStores s blank) ((twoStores_right s blank 1).trans rfl)
  dsimp only [l,r] at a
  simp only [twoStores_left,twoStores_right,twoStores_put_next,value,
    show blank 0 = [] from rfl,marks_len,List.append_nil] at a
  have h : put blank 0 (marks n) = init := by
    funext i
    fin_cases i <;> rfl
  rw [h] at a
  obtain ⟨u,hu,z,b,contents⟩ := numeralOutputBlock_runs n
  have c := move_run (r 1) (l dst) (bank_groups_disjoint _ _) (twoStores s z)
  dsimp only [l,r] at c
  simp only [twoStores_left,twoStores_right,twoStores_put_next,twoStores_put_first,contents] at c
  have size := grow_on_bank b (1 : Bank FinalHard.unaryField.work)
  change (z 1).length ≤ (init 1).length+u at size
  rw [contents,show init 1 = [] from rfl,List.length_nil,Nat.zero_add] at size
  have bound : boundedStore (put z 1 []) (n+u) := by
    intro j
    by_cases same : j = 1
    · subst j
      simp only [put_here,List.length_nil,Nat.zero_le]
    · rw [put_other _ same]
      apply (grow_on_bank b j).trans
      have le : (init j).length ≤ n := by
        fin_cases j <;> first | exact (marks_len n).le | exact Nat.zero_le n
      exact Nat.add_le_add_right le u
  obtain ⟨v,hv,clean⟩ := blankBanks_runs (put z 1 []) (n+u) bound
  have run := Block.seq_run a (Block.seq_run (lift_next_run s b)
    (Block.seq_run c (lift_next_run (put s dst (field.reverse++s dst)) clean)))
  change v ≤ (3*(n+u)+1)*4+1 at hv
  exact ⟨_,by omega,run⟩

#print axioms numericMachineBlock_exec
#print axioms numeralOutputBlock_runs
#print axioms appendNumeralField_runs

end WidthPaper.ReductionComplete.Normalize

