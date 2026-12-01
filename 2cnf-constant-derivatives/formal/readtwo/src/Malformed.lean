import BlockControl
import BlockInvoke
import PhysicalScheduler

namespace WidthPaper.ReadTwo.Complete.PhysicalScheduler
open StackBlocks
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

theorem constant_wire (bits : Word) (r : Bank Word) :
    ∃ s, Exec (constantWire bits) r bits.length s ∧ s output = bits++r output := by
  have pushes (bs : Word) (r : Bank Word) : ∃ s, Exec (bs.flatMap (push output)) r bs.length s ∧
      s output = bs.reverse++r output := by
    induction bs generalizing r with
    | nil => exact ⟨r,exe_nil _,rfl⟩
    | cons b bs ih =>
      let s := applyOps (writes [(output,.push b)]) r
      have start : Exec (push output b) r 1 s := exe_atom (fun _ => writes [(output,.push b)]) r
      obtain ⟨f,hr,hf⟩ := ih s
      refine ⟨f,by rw [List.flatMap_cons,List.length_cons,Nat.add_comm bs.length]; exact exe_append start hr,?_⟩
      simpa [s,applyOps,writes,StackOp.apply,List.reverse_cons,List.append_assoc] using hf
  simpa [constantWire] using pushes bits.reverse r

def mountedBody (r : BodyMachine.Bank Word) : Bank Word := mounted bodyPorts (fun _ => []) r
def validFlag (q : Fin BodyMachine.machine.states) : Ops := writes [(ok,.push (q == BodyMachine.accept))]

theorem parser_call (w : Word) :
    ∃ t ≤ 90*(w.length+2)^2+2, ∃ g : Frame BodyMachine.machine,
      Exec (invoke BodyMachine.machine bodyPorts validFlag)
        (fun j => if j.val = 0 then w else []) t (applyOps (validFlag g.state) (mountedBody g.stack)) ∧
      match readNumbers w with
      | none => g.state = BodyMachine.reject
      | some (n,k,cs) => ∃ garbage, g = BodyMachine.cfg BodyMachine.accept
          (BodyMachine.plain [] n.reverse k.reverse garbage (BodyMachine.signedStream cs).reverse) := by
  obtain ⟨t,ht,g,steps,result⟩ := BodyMachine.validate_raw w
  have wiring (i : Fin 10) : portOf bodyPorts (bodyPorts i) = some i := by fin_cases i <;> rfl
  have halt : BodyMachine.machine.action g.state (fun k => (g.stack k).head?) = none := by
    cases eq : readNumbers w with
    | none =>
      simp only [eq] at result
      rw [result]
      rfl
    | some data =>
      obtain ⟨n,k,cs⟩ := data
      simp only [eq] at result
      obtain ⟨_,rfl⟩ := result
      simp [BodyMachine.cfg,BodyMachine.machine,BodyMachine.accept,BodyMachine.addr]
  have start : mountedBody ((BodyMachine.machine.initial w).stack) = (fun j : R => if j.val = 0 then w else []) := by
    funext j
    fin_cases j <;> rfl
  refine ⟨1+t+1,by omega,g,?_,result⟩
  rw [← start]
  exact exe_invoke BodyMachine.machine bodyPorts (fun _ => []) validFlag wiring _ steps halt

theorem reject_wire (target : Bool) (w : Word) (bad : readNumbers w = none) :
    ∃ t ≤ 90*(w.length+2)^2+7, (front target).Runs w t (rawWire target w) := by
  obtain ⟨u,hu,g,body,res⟩ := parser_call w
  simp only [bad] at res
  let r := applyOps (validFlag g.state) (mountedBody g.stack)
  have test : one ok (tops r) = false := by simp only [r,res]; rfl
  have out : r output = [] := by rfl
  let bits := Budget.input (StackHeader.payload 0) []
  obtain ⟨s,write,hw⟩ := constant_wire bits r
  have branchRun : Exec (branch (one ok) (onValid target) (constantWire bits)) r (1+bits.length) s := exe_no (one ok) (onValid target) (constantWire bits) test write
  have actual : Exec (code target) ((runMachine (code target)).initial w).stack (u+(1+bits.length)) s :=
    exe_append body branchRun
  have h := exec_program actual
  have size : bits.length = 3 := rfl
  have ex : s 1 = rawWire target w := by
    change s output = _
    rw [hw,out,List.append_nil]
    simp only [rawWire,bad]
    rfl
  rw [ex] at h
  exact ⟨_,by omega,h⟩

/-- Full front-to-DP execution for every malformed raw word and both targets. -/
theorem reject_malformed (target : Bool) (w : Word) (bad : readNumbers w = none) :
    ∃ t ≤ (24*2360^2+100)*(w.length+2)^2, (solver target).Runs w t [false] := by
  obtain ⟨a,ha,hfront⟩ := reject_wire target w bad
  obtain ⟨b,correct,c,hc,backend⟩ := backend_runs_reference target w
  have no : ¬RawReadTwoLanguage (bit target) w := by
    rintro ⟨x,rfl,_,_⟩
    rw [readNumbers_encoded] at bad
    contradiction
  have hb : b = false := Bool.eq_false_iff.mpr (fun h => no (correct.mp h))
  subst b
  refine ⟨a+1+c,?_,.then hfront backend⟩
  have pos : 0 < (w.length+2)^2 := by positivity
  rw [Nat.add_mul]
  omega

#print axioms parser_call
#print axioms reject_wire
#print axioms reject_malformed
end WidthPaper.ReadTwo.Complete.PhysicalScheduler
