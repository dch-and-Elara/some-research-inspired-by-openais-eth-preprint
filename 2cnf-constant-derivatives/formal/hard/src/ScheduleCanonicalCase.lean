import ScheduleNumeralOutput
import AddressClassifySource

set_option autoImplicit false

namespace WidthPaper.ReductionComplete.Normalize

open ReadTwo FinalHard.Blocks StackWire

private def pushOutput {k : Nat} : Word → Block k
  | [] => Block.skip
  | b::bs => (pushOutput bs).seq (changeOne 1 (.push b))

private theorem pushOutput_runs {k : Nat} (w : Word) (s : Store k) :
    (pushOutput w).Run s (2*w.length+1) (put s 1 (w++s 1)) := by
  induction w with
  | nil => simpa only [pushOutput,List.length_nil,Nat.mul_zero,Nat.zero_add,List.nil_append,put_same]
      using Block.skip_run s
  | cons b bs ih =>
    have B := changeOne_run (1 : Bank k) (.push b) (put s 1 (bs++s 1))
    simp only [put_here,StackOp.apply,put_again] at B
    simpa only [pushOutput,List.length_cons,Nat.mul_succ,List.cons_append,Nat.add_assoc,Nat.add_comm 1 2]
      using Block.seq_run ih B

abbrev caseBranchWork (k : Nat) := k+classifySourceMachine.work+2

private abbrev clsBank (k : Nat) := nextBanks k classifySourceMachine.work
private abbrev runBank (k : Nat) := firstBanks k classifySourceMachine.work

private def branchAfterClassification (main : Machine) (yes no : Word) : Block (caseBranchWork main.work) :=
  let c := clsBank main.work
  let r := runBank main.work
  Block.test (fun tops => tops (c 1) == some true) (liftBlock r (numericMachineBlock main))
    ((changeOne (c 1) .pop).seq (Block.test (fun tops => tops (c 1) == some true)
      (liftBlock r (pushOutput no)) (liftBlock r (pushOutput yes))))

def canonicalCaseBlock (main : Machine) (yes no : Word) : Block (caseBranchWork main.work) :=
  let c := clsBank main.work
  let r := runBank main.work
  (copyForward (r 0) (c 0) (c 1)).seq
    ((liftBlock c (numericMachineBlock classifySourceMachine)).seq (branchAfterClassification main yes no))

private theorem caseChoice_runs (main : Machine) (yes no : Word) (s : Store main.work)
    (q : Store classifySourceMachine.work) (c : AddressCase) (w : Word)
    (classification : q 1 = caseWord c)
    (limit : Nat) (liveRun : c = .useSchedule → ∃ u ≤ limit, ∃ r, (numericMachineBlock main).Run s u r ∧ r 1 = w)
    (sy : c = .triviallyYes → w = yes++s 1) (sn : c = .emptyClause → w = no++s 1)
    :
    ∃ t ≤ limit+2*max yes.length no.length+5, ∃ z,
      (branchAfterClassification main yes no).Run (twoStores s q) t z ∧
      z (runBank main.work 1) = w := by
  let k := main.work
  let bank := clsBank k 1
  let bool : Tops (caseBranchWork k) → Bool := fun tp => tp bank == some true
  have flag : bool (tops (twoStores s q)) = ((caseWord c)[0]?.getD false) := by
    change ((twoStores s q bank).head? == some true) = _
    rw [show twoStores s q bank = q 1 from twoStores_right ..,classification]
    cases c <;> rfl
  have doPop (b : Bool) (h : q 1 = [false,b]) :
      (changeOne bank .pop).Run (twoStores s q) 2 (twoStores s (put q 1 [b])) := by
    have A := changeOne_run bank .pop (twoStores s q)
    simpa only [bank,clsBank,twoStores_right,twoStores_put_next,h,StackOp.apply,List.tail_cons] using A
  have secondFlag (b : Bool) : bool (tops (twoStores s (put q 1 [b]))) = b := by
    change ((twoStores s (put q 1 [b]) bank).head? == some true) = b
    rw [twoStores_right,put_here]
    cases b <;> rfl
  have yn := Nat.le_max_left yes.length no.length
  have nn := Nat.le_max_right yes.length no.length
  cases c with
  | triviallyYes =>
    have pop := doPop false classification
    have B := lift_first_run (put q 1 [false]) (pushOutput_runs yes s)
    have more := Block.test_no (yes := liftBlock (runBank k) (pushOutput no)) (secondFlag false) B
    exact ⟨2+(2*yes.length+1+1)+1,by omega,_,Block.test_no flag (Block.seq_run pop more),
      (twoStores_left ..).trans ((put_here ..).trans (sy rfl).symm)⟩
  | emptyClause =>
    have pop := doPop true classification
    have B := lift_first_run (put q 1 [true]) (pushOutput_runs no s)
    have more := Block.test_yes (no := liftBlock (runBank k) (pushOutput yes)) (secondFlag true) B
    exact ⟨2+(2*no.length+1+1)+1,by omega,_,Block.test_no flag (Block.seq_run pop more),
      (twoStores_left ..).trans ((put_here ..).trans (sn rfl).symm)⟩
  | useSchedule =>
    obtain ⟨u,hu,z,B,hz⟩ := liveRun rfl
    exact ⟨u+1,by omega,_,Block.test_yes flag (lift_first_run q B),(twoStores_left ..).trans hz⟩

#print axioms canonicalCaseBlock
#print axioms caseChoice_runs

/-- The classifier consumes a charged copy. The live branch sees the
unchanged original input on its own physical banks. The fixed branches
produce their words directly in the same machine. -/
theorem canonicalCaseBlock_runs (main : Machine) (yes no : Word) (s : SAT3) (out : Word) (limit : Nat)
    (liveRun : specificationCase s = .useSchedule →
      ∃ t ≤ limit, main.Runs (main.initial s.word) t out)
    (sy : specificationCase s = .triviallyYes → out = yes)
    (sn : specificationCase s = .emptyClause → out = no) :
    ∃ u ≤ 6*s.word.length+2+(4*addressRowsCost s.word.length+13)
        +(limit+2*max yes.length no.length+5),
      (canonicalCaseBlock main yes no).machine.Runs ((canonicalCaseBlock main yes no).machine.initial s.word) u out := by
  let k := main.work
  let d := classifySourceMachine.work
  let p := (main.initial s.word).stack
  let blank : Store d := fun _ => []
  let cp := (classifySourceMachine.initial s.word).stack
  let a := runBank k
  let b := clsBank k
  have hne : b 0 ≠ b 1 := fun h => by
    have x := congrArg Fin.val (b.injective h)
    exact Nat.zero_ne_one x
  have P := copyForward_runs (a 0) (b 0) (b 1) (bank_groups_disjoint _ _) (bank_groups_disjoint _ _)
    hne (@twoStores k d p blank) ((twoStores_right ..).trans rfl)
  have init : put blank 0 s.word = cp := by
    funext j
    by_cases h : j = 0
    · subst j
      exact put_here ..
    · have v : j.val ≠ 0 := fun e => h (Fin.ext e)
      change put blank 0 s.word j = if j.val = 0 then s.word else []
      rw [put_other _ h,if_neg v]
  have P' : (copyForward (a 0) (b 0) (b 1)).Run
      (@twoStores k d p blank) (6*s.word.length+2) (@twoStores k d p cp) := by
    have hd : (@twoStores k d p blank) (a 0) = s.word := (twoStores_left ..).trans rfl
    have he : (@twoStores k d p blank) (b 0) = [] := (twoStores_right ..).trans rfl
    rw [hd,he,List.append_nil] at P
    have hf : put (@twoStores k d p blank) (b 0) s.word = @twoStores k d p cp := by
      change put (@twoStores k d p blank) (nextBanks k d 0) s.word = _
      rw [twoStores_put_next,init]
    rwa [hf] at P
  obtain ⟨v,hv,C⟩ := classifySourceMachine_runs s
  obtain ⟨q,Q,read⟩ := numericMachineBlock_exec C
  have D : (numericMachineBlock classifySourceMachine).Run cp v q := Q
  have live' : specificationCase s = .useSchedule →
      ∃ u ≤ limit, ∃ r, (numericMachineBlock main).Run p u r ∧ r 1 = out := by
    intro h
    obtain ⟨u,hu,U⟩ := liveRun h
    obtain ⟨r,R,hr⟩ := numericMachineBlock_exec U
    exact ⟨u,hu,r,R,hr⟩
  have py (h : specificationCase s = .triviallyYes) : out = yes++p 1 :=
    (sy h).trans (List.append_nil _).symm
  have pn (h : specificationCase s = .emptyClause) : out = no++p 1 :=
    (sn h).trans (List.append_nil _).symm
  obtain ⟨v',hv',z,E,outRead⟩ := caseChoice_runs main yes no p q (specificationCase s) out read limit live' py pn
  have beginRun := @twoStores_initial k d (numericMachineBlock main) (canonicalCaseBlock main yes no) s.word
  change @twoStores k d p blank = ((canonicalCaseBlock main yes no).machine.initial s.word).stack at beginRun
  rw [beginRun] at P'
  have run := Block.seq_run P' (Block.seq_run (lift_next_run p D) E)
  exact ⟨_,by omega,outRead ▸ run.physical⟩

#print axioms canonicalCaseBlock_runs

end WidthPaper.ReductionComplete.Normalize

