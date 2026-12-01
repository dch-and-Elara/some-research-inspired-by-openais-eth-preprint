import GateResident
import CompactGateCount
namespace WidthPaper.FinalHard.RawTableau.GateWalk
open WidthPaper.FinalHard.Blocks WidthPaper.FinalHard.Blocks.Block
open WidthPaper.ReductionComplete.StackWire
open Paper7.WordSimulation.MultiTape Paper7.WordSimulation.MultiTape.RelativeSSA
open WidthPaper.Emitter GateFields Resident
set_option autoImplicit false
set_option maxHeartbeats 1200000

def frame (w m j : Nat) (inp out pins a b op u v z : Word) : Store 12 :=
  ![inp,[],a,b,op,marks w,marks m,marks j,out,u,v,z,pins,[]]
def clean (w m j : Nat) (inp out pins : Word) : Store 12 :=
  frame w m j inp out pins [] [] [] [] [] []

private def cleanup : Block 12 := seq (clear 2) (seq (clear 3) (seq (clear 9)
  (seq (clear 10) (seq (clear 11) (changeOne 7 (.push true))))))

private theorem cleanup_runs (w m j : Nat) (inp out pins a b u v z : Word) :
    cleanup.Run (frame w m j inp out pins a b [] u v z)
      (3*(a.length+b.length+u.length+v.length+z.length)+7) (clean w m (j+1) inp out pins) := by
  let S := frame w m j inp out pins
  let s0 := S a b [] u v z
  let s1 := S [] b [] u v z
  let s2 := S [] [] [] u v z
  let s3 := S [] [] [] [] v z
  let s4 := S [] [] [] [] [] z
  let s5 := S [] [] [] [] [] []
  have e1 : put s0 2 []=s1 := by funext i;fin_cases i <;> rfl
  have e2 : put s1 3 []=s2 := by funext i;fin_cases i <;> rfl
  have e3 : put s2 9 []=s3 := by funext i;fin_cases i <;> rfl
  have e4 : put s3 10 []=s4 := by funext i;fin_cases i <;> rfl
  have e5 : put s4 11 []=s5 := by funext i;fin_cases i <;> rfl
  have e6 : put s5 7 (true::s5 7)=clean w m (j+1) inp out pins := by funext i;fin_cases i <;> rfl
  have A := clear_run 2 s0; rw [e1] at A
  have B := clear_run 3 s1; rw [e2] at B
  have C := clear_run 9 s2; rw [e3] at C
  have D := clear_run 10 s3; rw [e4] at D
  have E := clear_run 11 s4; rw [e5] at E
  have F := changeOne_run 7 (.push true) s5;rw [show StackOp.apply _ (s5 7)=true::s5 7 from rfl,e6] at F
  have run := seq_run A (seq_run B (seq_run C (seq_run D (seq_run E F))))
  change cleanup.Run _ (3*a.length+1+(3*b.length+1+(3*u.length+1+(3*v.length+1+(3*z.length+1+2))))) _ at run
  convert run using 1;omega

abbrev AW := 12+addressSpace+2
abbrev Work := AW+FinalHard.unaryField.work+2
def localBank := firstBanks 12 addressSpace
def addrBank := firstBanks AW FinalHard.unaryField.work
def pack (s : Store 12) := twoStores (twoStores s (Resident.blank addressSpace)) PhysicalFields.blank
def baseLift (a : Block 12) := liftBlock addrBank (liftBlock localBank a)
def arithLift (a : Block AW) := liftBlock addrBank a

def predA := readyPred true 9 (by decide)
def predB := readyPred false 10 (by decide)
def writeRows : Block Work := dynamicFourRows (localBank 8) (localBank 9) (localBank 10) (localBank 11) (localBank 4)
def step : Block Work := seq (baseLift CompactGate.readGate)
  (seq (arithLift predA) (seq (arithLift predB) (seq (arithLift readyOut) (seq writeRows (baseLift cleanup)))))

def stepFee (N : Nat) : Nat := 100*(N+1)+
  10*AddressMachine.predPrinter.fee.eval N+5*AddressMachine.outPrinter.fee.eval N+
  28*(18*(2*N)+16*(8*(2*N+1)^2+2)+8)+100

theorem step_runs (w m j : Nat) (g : Gate) (tail out pins : Word) (N : Nat)
    (hj : j≤m) (bound : w≤N ∧ m≤N ∧ g.x≤N ∧ g.y≤N) :
    ∃ t ≤ stepFee N, step.Run (pack (clean w m j (CompactGate.encodedGate g++tail) out pins)) t
      (pack (clean w m (j+1) tail ((fieldsWire (gateFields w m j g)).reverse++out) pins)) := by
  let va : Fin 4→Nat := ![w,m,j,g.x]
  let vb : Fin 4→Nat := ![w,m,j,g.y]
  let U := addr w m j g.x
  let V := addr w m j g.y
  let Z := outAddr w m j
  let S := frame w m j tail out pins (marks g.x) (marks g.y) (marks g.lut.val)
  let ini := clean w m j (CompactGate.encodedGate g++tail) out pins
  let s0 := S [] [] []
  let s1 := S (marks U) [] []
  let s2 := S (marks U) (marks V) []
  let s3 := S (marks U) (marks V) (marks Z)
  have ar := CompactGate.readGate_runs ini g tail rfl
  have ee : CompactGate.afterRead ini g tail=s0 := by funext i;fin_cases i <;> simp [CompactGate.afterRead,ini,clean,frame,s0,S,put]
  rw [ee] at ar
  have A := lift_first_run PhysicalFields.blank (lift_first_run (Resident.blank addressSpace) ar)
  have ha : ∀ i,va i ≤ N := by intro i;fin_cases i <;> first | exact bound.1 | exact bound.2.1 | exact hj.trans bound.2.1 | exact bound.2.2.1
  have hb : ∀ i,vb i ≤ N := by intro i;fin_cases i <;> first | exact bound.1 | exact bound.2.1 | exact hj.trans bound.2.1 | exact bound.2.2.2
  obtain ⟨ta,hta,ra⟩ := readyPred_runs true 9 (by decide) va N ha s0 (by intro i;fin_cases i <;> rfl)
  have e1 : put s0 9 (marks (addr (va 0) (va 1) (va 2) (va 3))++s0 9)=s1 := by
    funext i;fin_cases i <;> first | rfl | exact List.append_nil _
  rw [e1] at ra
  obtain ⟨tb,htb,rb⟩ := readyPred_runs false 10 (by decide) vb N hb s1 (by intro i;fin_cases i <;> rfl)
  have e2 : put s1 10 (marks (addr (vb 0) (vb 1) (vb 2) (vb 3))++s1 10)=s2 := by
    funext i;fin_cases i <;> first | rfl | exact List.append_nil _
  rw [e2] at rb
  obtain ⟨tc,htc,rc⟩ := readyOut_runs va N ha s2 (by intro i;fin_cases i <;> rfl)
  have e3 : put s2 11 (marks (outAddr (va 0) (va 1) (va 2))++s2 11)=s3 := by
    funext i;fin_cases i <;> first | rfl | exact List.append_nil _
  rw [e3] at rc
  let ss := twoStores s3 (Resident.blank addressSpace)
  let f := fun i : Bank AW => if i=localBank 9 then U else if i=localBank 10 then V else Z
  have sep (i k : Bank 12) (hk : i≠k) : localBank i≠localBank k := fun e=> hk (localBank.injective e)
  have f9 : f (localBank 9)=U := by simp [f]
  have f10 : f (localBank 10)=V := by simp [f,sep 10 9 (by decide)]
  have f11 : f (localBank 11)=Z := by simp [f,sep 11 9 (by decide),sep 11 10 (by decide)]
  have data : ∀ i, i=localBank 9 ∨ i=localBank 10 ∨ i=localBank 11 →
      i≠localBank 8 ∧ i≠localBank 4 ∧ ss i=marks (f i) := by
    rintro i (rfl|rfl|rfl)
    · exact ⟨sep _ _ (by decide),sep _ _ (by decide),by rw [f9];exact twoStores_left ..⟩
    · exact ⟨sep _ _ (by decide),sep _ _ (by decide),by rw [f10];exact twoStores_left ..⟩
    · exact ⟨sep _ _ (by decide),sep _ _ (by decide),by rw [f11];exact twoStores_left ..⟩
  obtain ⟨td,htd,rd⟩ := dynamicFourRows_runs (localBank 8) (localBank 9) (localBank 10)
    (localBank 11) (localBank 4) f ss w m j g hj (twoStores_left ..) (sep _ _ (by decide)) f9 f10 f11 data
  let result := (fieldsWire (gateFields w m j g)).reverse++out
  let s4 := frame w m j tail result pins (marks g.x) (marks g.y) [] (marks U) (marks V) (marks Z)
  have e4 : put (put ss (localBank 4) []) (localBank 8) ((fieldsWire (gateFields w m j g)).reverse++ss (localBank 8))
      =twoStores s4 (Resident.blank addressSpace) := by
    unfold ss localBank; rw [twoStores_put_first,twoStores_put_first,twoStores_left]
    apply congrArg (fun s : Store 12 => twoStores s (Resident.blank addressSpace))
    funext i;fin_cases i <;> rfl
  rw [e4] at rd
  have ce := cleanup_runs w m j tail result pins (marks g.x) (marks g.y) (marks U) (marks V) (marks Z)
  simp only [marks_len] at ce
  have E := lift_first_run PhysicalFields.blank (lift_first_run (Resident.blank addressSpace) ce)
  have r := seq_run A (seq_run (lift_first_run PhysicalFields.blank ra) (seq_run (lift_first_run PhysicalFields.blank rb)
    (seq_run (lift_first_run PhysicalFields.blank rc) (seq_run rd E))))
  have bu : U≤w+m := addr_le w m j g.x hj
  have bv : V≤w+m := addr_le w m j g.y hj
  have bz : Z≤w+m := outAddr_le w m j
  have op := g.lut.isLt
  have sq : (w+m+1)^2 ≤ (2*N+1)^2 := Nat.pow_le_pow_left (by omega) 2
  refine ⟨_,?_,r⟩;unfold stepFee;omega

end WidthPaper.FinalHard.RawTableau.GateWalk
#print axioms WidthPaper.FinalHard.RawTableau.GateWalk.step_runs
