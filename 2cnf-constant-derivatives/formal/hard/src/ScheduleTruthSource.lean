import ScheduleSource
import ScheduleTruthFinish
import ScheduleTruthCap

set_option autoImplicit false

namespace WidthPaper.ReductionComplete.Normalize

open ReadTwo CNFCompiler CNFTrace FinalHard.Blocks StackWire

private def stripSeedRegisters (zero : Bool) : Block 12 :=
  ((List.replicate (seedBits zero).length ()).foldr
    (fun _ rest => (changeOne 5 .pop).seq rest) Block.skip)

private theorem stripSeedRegisters_runs (zero : Bool) (q : Store 12) (inputs : Nat)
    (given : q 5 = marks (inputs+(seedBits zero).length)) :
    (stripSeedRegisters zero).Run q (2*(seedBits zero).length+1) (put q 5 (marks inputs)) := by
  have loops (m : Nat) (s : Store 12) (h : s 5 = marks (inputs+m)) :
      ((List.replicate m ()).foldr (fun _ rest => (changeOne 5 .pop).seq rest) Block.skip).Run
        s (2*m+1) (put s 5 (marks inputs)) := by
    induction m generalizing s with
    | zero =>
      change s 5 = marks inputs at h
      rw [← h,put_same]
      exact Block.skip_run s
    | succ m ih =>
      let t := put s 5 (marks (inputs+m))
      have a := changeOne_run 5 .pop s
      rw [show s 5 = true::marks (inputs+m) from h.trans (marks_cons _).symm] at a
      have a' : (changeOne 5 .pop).Run s 2 t := by
        simpa only [StackOp.apply,List.tail_cons,t] using a
      have b := ih t (put_here ..)
      rw [show put t 5 (marks inputs) = put s 5 (marks inputs) from put_again ..] at b
      have run := Block.seq_run a' b
      have t' : 2+(2*m+1) = 2*(m+1)+1 := by omega
      rw [t'] at run
      exact run
  exact loops _ q given

private def truthAfter {d : Nat} (zero : Bool) (wire count pin : Bank d) : Block (d+14) :=
  let l := firstBanks d 12
  let r := nextBanks d 12
  (move (l wire) (r 0)).seq
    ((copyForward (l count) (r 5) (r 7)).seq
      ((copyForward (l pin) (r 6) (r 7)).seq
        (liftBlock r ((stripSeedRegisters zero).seq emitTruthTable))))

private theorem truthAfter_runs {d : Nat} (zero : Bool) (wire count pin : Bank d)
    (s : Store d) (net : Emitter.ScheduledNet) (M : Nat)
    (contents : s wire = (gateStream net.gates.toList).reverse)
    (digits : s count = marks (net.inputs+(seedBits zero).length))
    (result : s pin = marks net.output) (nw : count ≠ wire) (pw : pin ≠ wire)
    (fit : net.inputs+net.gates.size ≤ M) (out : net.output ≤ M)
    (args : ∀ g ∈ net.gates.toList, gateOperandA g ≤ M ∧ gateOperandB g ≤ M) :
    ∃ t ≤ 3*(gateStream net.gates.toList).length+12*M+80+
        ((110*M+167)*net.gates.size+55*M+42),
      (truthAfter zero wire count pin).Run (twoStores s (fun _ : Bank 12 => [])) t
        (twoStores (put s wire []) (truthStreamStore []
          ((numericCNFWire (FinalEmitter.scheduledRawRows net)).reverse)
          (net.inputs+net.gates.size) net.output)) := by
  let l := firstBanks d 12
  let r := nextBanks d 12
  let blank : Store 12 := fun _ => []
  let w := gateStream net.gates.toList
  let F := net.inputs+(seedBits zero).length
  let z := put s wire []
  let a := put blank 0 w
  let b := put a 5 (marks F)
  let c := put b 6 (marks net.output)
  have pre := move_run (l wire) (r 0) (bank_groups_disjoint _ _).symm (twoStores s blank)
  dsimp only [l,r] at pre
  simp only [twoStores_left,twoStores_right,twoStores_put_first,twoStores_put_next,
    contents,show blank 0 = [] from rfl,List.length_reverse,List.reverse_reverse,List.append_nil] at pre
  have countOn : z count = marks F := (put_other _ nw _).trans digits
  have pinOn : z pin = marks net.output := (put_other _ pw _).trans result
  have r5 : r 5 ≠ r 7 := fun h => (by decide : (5 : Bank 12) ≠ 7) (r.injective h)
  have r6 : r 6 ≠ r 7 := fun h => (by decide : (6 : Bank 12) ≠ 7) (r.injective h)
  have u := copyForward_runs (l count) (r 5) (r 7) (bank_groups_disjoint _ _)
    (bank_groups_disjoint _ _) r5 (twoStores z a) ((twoStores_right z a 7).trans rfl)
  have v := copyForward_runs (l pin) (r 6) (r 7) (bank_groups_disjoint _ _)
    (bank_groups_disjoint _ _) r6 (twoStores z b) ((twoStores_right z b 7).trans rfl)
  dsimp only [l,r] at u v
  simp only [twoStores_left,twoStores_right,twoStores_put_next,countOn,show a 5 = [] from rfl,
    List.append_nil,marks_len] at u
  simp only [twoStores_left,twoStores_right,twoStores_put_next,pinOn,show b 6 = [] from rfl,
    List.append_nil,marks_len] at v
  have strip := stripSeedRegisters_runs zero c net.inputs rfl
  have coreInput : put c 5 (marks net.inputs) = truthStreamStore w [] net.inputs net.output := by
    funext j
    fin_cases j <;> rfl
  rw [coreInput] at strip
  obtain ⟨t,ht,run⟩ := emitTruthTable_runs net M fit out args
  have all := Block.seq_run pre (Block.seq_run u (Block.seq_run v
    (lift_next_run z (Block.seq_run strip run))))
  have bnd : (seedBits zero).length ≤ 4 := by cases zero <;> decide
  refine ⟨_,?_,all⟩
  change _ ≤ 3*(gateStream net.gates.toList).length+12*M+80+((110*M+167)*net.gates.size+55*M+42)
  dsimp only [F]
  omega

abbrev rawRowsWork (zero : Bool) := entryWork zero+62+12+2

def rawRowsBlock (zero : Bool) : Block (rawRowsWork zero) :=
  let d := entryWork zero
  (liftBlock (firstBanks (d+62) 12) (gateSourceBlock zero)).seq
    (truthAfter zero (nextBanks d 60 (scheduleBank 7))
      (firstBanks d 60 (seedBankRoute zero).fresh) (nextBanks d 60 (scheduleBank 8)))

def rawRowsBudget (L : Nat) (zero : Bool) : Nat :=
  let M := gateOrdinalEnvelope L
  gateSourceBudget L zero+3*(gateSourceBudget L zero)+12*M+80+
    ((110*M+167)*M+55*M+42)

set_option maxHeartbeats 3000000 in
theorem rawRowsBlock_runs (s : SAT3) (zero : Bool)
    (h : CNFTrace.live (CanonicalTrace.source s)) (pos : 0 < (normalized (CanonicalTrace.source s)).length) :
    let net := Emitter.scheduledNet (CanonicalTrace.source s) zero pos
    ∃ t ≤ rawRowsBudget s.word.length zero, ∃ z : Store (entryWork zero+62),
      (rawRowsBlock zero).Run ((rawRowsBlock zero).machine.initial s.word).stack t
        (@twoStores (entryWork zero+62) 12 z (truthStreamStore [] ((numericCNFWire (FinalEmitter.scheduledRawRows net)).reverse)
          (net.inputs+net.gates.size) net.output)) := by
  dsimp only
  let net := Emitter.scheduledNet (CanonicalTrace.source s) zero pos
  let d := entryWork zero
  let w := nextBanks d 60 (scheduleBank 7)
  let i := firstBanks d 60 (seedBankRoute zero).fresh
  let o := nextBanks d 60 (scheduleBank 8)
  let M := gateOrdinalEnvelope s.word.length
  obtain ⟨u,hu,a,b,src,c,e,f⟩ := gateSourceBlock_runs s zero h pos
  let q := twoStores a (scheduleFrame b)
  have wire : q w = (gateStream net.gates.toList).reverse :=
    (twoStores_right a (scheduleFrame b) (scheduleBank 7)).trans
      ((twoStores_left b (fun _ : Bank 40 => []) 7).trans c)
  have pin : q o = marks net.output :=
    (twoStores_right a (scheduleFrame b) (scheduleBank 8)).trans
      ((twoStores_left b (fun _ : Bank 40 => []) 8).trans e)
  have count : q i = marks (net.inputs+(seedBits zero).length) := (twoStores_left a (scheduleFrame b) _).trans f
  have nn := sourceGateOrdinalCap s zero pos
  obtain ⟨out,cap⟩ := scheduledNetOperandBounds s zero pos
  have different : o ≠ w := fun x => (by decide : (7 : Bank 18) ≠ 8)
    (scheduleBank.injective ((nextBanks d 60).injective x)).symm
  obtain ⟨t,ht,run⟩ := truthAfter_runs zero w i o q net M wire count pin (bank_groups_disjoint _ _) different nn out cap
  let blank : Store 12 := fun _ => []
  have begin := lift_first_run blank src
  have init : twoStores ((gateSourceBlock zero).machine.initial s.word).stack blank =
      ((rawRowsBlock zero).machine.initial s.word).stack :=
    twoStores_initial (gateSourceBlock zero) (rawRowsBlock zero) s.word
  rw [init] at begin
  have result := Block.seq_run begin run
  have len := grow_on_bank src w
  have start : ((gateSourceBlock zero).machine.initial s.word).stack w = [] := rfl
  change (q w).length ≤ (((gateSourceBlock zero).machine.initial s.word).stack w).length+u at len
  rw [wire,start,List.length_reverse,List.length_nil,Nat.zero_add] at len
  have g : net.gates.size ≤ M := by change net.inputs+net.gates.size ≤ M at nn; omega
  have pad := Nat.mul_le_mul_left (110*M+167) g
  refine ⟨u+t,?_,put q w [],result⟩
  change t ≤ 3*(gateStream net.gates.toList).length+12*M+80+
    ((110*M+167)*net.gates.size+55*M+42) at ht
  change _ ≤ gateSourceBudget s.word.length zero+3*gateSourceBudget s.word.length zero+12*M+80+
    ((110*M+167)*M+55*M+42)
  omega

#print axioms rawRowsBlock_runs

end WidthPaper.ReductionComplete.Normalize
