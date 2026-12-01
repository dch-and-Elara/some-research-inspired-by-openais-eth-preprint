import Malformed
import MountedCalls
import Projection

namespace WidthPaper.ReadTwo.Complete.PhysicalScheduler
open StackBlocks
open BodyMachine (signedStream)
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 20000

def ready (n k count : Word) (cs : List NumClause) : Bank Word :=
  applyOps (validFlag BodyMachine.accept) (mountedBody (BodyMachine.plain [] n.reverse k.reverse count (signedStream cs).reverse))

def auditedBlock := reverseOnto records src ++ prepareKeys ++ invoke OccurrenceBank.machine occurrencePorts

theorem record_check (n k count : Word) (cs : List NumClause) :
    ∃ t ≤ 12*(signedStream cs).length^2+22*(signedStream cs).length+8, ∃ s : Bank Word,
      Exec auditedBlock (ready n k count cs) t s ∧
      s src = signedStream cs ∧ s output = [] ∧ s varCount = n.reverse ∧ s budget = k.reverse ∧
      ((s tokens).head? = some true ↔ ∀ a, (keysOf cs).count a ≤ 2) ∧
      ((∀ a, (keysOf cs).count a ≤ 2) → s tokens = true::List.replicate (lastCount (keysOf cs)) true) := by
  let r := ready n k count cs
  let w := signedStream cs
  let keys := keysOf cs
  let kw := OccurrenceBank.keysWord keys
  let p := StackBlocks.set (StackBlocks.set r records []) src w
  let q := StackBlocks.set p query kw
  have rev := reverse_spec r records src (by decide)
  have s0 : r src = [] := rfl
  have r0 : r records = w.reverse := rfl
  rw [r0,s0,List.length_reverse,List.reverse_reverse,List.append_nil] at rev
  obtain ⟨u,hu,proj⟩ := project_occurrences cs p (Function.update_self ..) rfl rfl rfl rfl
  obtain ⟨v,hv,g,occ,ok,cnt,_⟩ := physical_occurrence_call keys q
  have mounted_eq : mounted occurrencePorts q (OccurrenceBank.machine.initial kw).stack = q := by
    funext j
    fin_cases j <;> rfl
  rw [mounted_eq] at occ
  have size : kw.length ≤ w.length := occurrence_size cs
  have sq := Nat.pow_le_pow_left size 2
  let s := mounted occurrencePorts q g.stack
  refine ⟨(3*w.length+1+u)+v,?_,s,exe_append (exe_append rev proj) occ,rfl,rfl,rfl,rfl,ok,cnt⟩
  change u ≤ 19*w.length+4 at hu
  change v ≤ 12*kw.length^2+3 at hv
  change _ ≤ 12*w.length^2+22*w.length+8
  omega

/-- All canonically encoded violations of the occurrence bound are
rejected by the original front followed by the actual DP program. -/
theorem reject_overread (target : Bool) (x : Raw2CNF) (bad : ¬x.ReadTwo) :
    ∃ t ≤ (24*2360^2+200)*(x.word.length+2)^2, (solver target).Runs x.word t [false] := by
  let cs := x.clauses.map (List.map recordOf)
  let n := StackHeader.payload x.n
  let k := StackHeader.payload x.budget
  obtain ⟨a,ha,g,parse,res⟩ := parser_call x.word
  rw [readNumbers_encoded] at res
  obtain ⟨cnt,rfl⟩ := res
  change Exec _ _ a (ready n k cnt cs) at parse
  obtain ⟨u,hu,s,check,_,out,_,_,valid,_⟩ := record_check n k cnt cs
  have no : ¬ ∀ w, (keysOf cs).count w ≤ 2 := by
    simpa only [cs,keysOf_records,← StackRawKeys.readTwo_iff] using bad
  have fail : one tokens (tops s) = false := by
    apply Bool.eq_false_iff.mpr
    intro h
    exact no (valid.mp (beq_iff_eq.mp h))
  let bits := Budget.input (StackHeader.payload 0) []
  obtain ⟨f,write,result⟩ := constant_wire bits s
  have after : Exec (onValid target) (ready n k cnt cs) (u+(1+bits.length)) f :=
    exe_append check (exe_no _ _ _ fail write)
  have accepted : one ok (tops (ready n k cnt cs)) = true := rfl
  have all : Exec (code target) ((runMachine (code target)).initial x.word).stack
      (a+(1+(u+(1+bits.length))+1)) f := exe_append parse (exe_yes _ _ _ accepted after)
  have frontRun := exec_program all
  have notTwo := Bool.eq_false_iff.mpr (bad ∘ (numReadTwo_spec x).mp)
  have ret : f 1 = rawWire target x.word := by
    change f output = _
    rw [result,out,List.append_nil]
    simp only [rawWire,readNumbers_encoded,notTwo,Bool.false_eq_true,if_false]
    rfl
  rw [ret] at frontRun
  obtain ⟨b,correct,t,ht,endRun⟩ := backend_runs_reference target x.word
  have nope : ¬RawReadTwoLanguage (bit target) x.word := by
    rintro ⟨y,same,two,_⟩
    exact bad (Raw2CNF.word_injective same ▸ two)
  have hbit := Bool.eq_false_iff.mpr (nope ∘ correct.mp)
  subst b
  have len : bits.length = 3 := rfl
  have scale := BodyMachine.signedStream_length x.clauses
  have raw : (x.clauses.flatMap (listWord literalWord)).length ≤ x.word.length := by
    simp only [Raw2CNF.word,listWord,List.length_append]
    omega
  have sz : (signedStream cs).length ≤ 2*x.word.length := scale.trans (Nat.mul_le_mul_left _ raw)
  have hu' := hu.trans (Nat.add_le_add_right (Nat.add_le_add
    (Nat.mul_le_mul_left 12 (Nat.pow_le_pow_left sz 2)) (Nat.mul_le_mul_left 22 sz)) 8)
  refine ⟨_,?_,.then frontRun endRun⟩
  rw [Nat.add_mul]
  nlinarith [Nat.zero_le (x.word.length^2)]

#print axioms record_check
#print axioms reject_overread
end WidthPaper.ReadTwo.Complete.PhysicalScheduler
