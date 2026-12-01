import AddressGateCapture
import AddressGateRegister

set_option autoImplicit false

namespace WidthPaper.ReductionComplete.Normalize

open ReadTwo FinalHard.Blocks StackWire CNFCompiler

def addressGateState (bits out : Word) (pin fresh acc : Nat) : Store 12 := fun i =>
  if i = 0 then bits else if i = 1 then marks pin
  else if i = 5 then marks fresh else if i = 6 then marks acc
  else if i = 8 then out else []

private def positivePin : Block 12 := assignBank 1 4 10
private def negativePin : Block 12 :=
  (assignBank 1 3 10).seq ((appendGateAndCapture .neg).seq (assignBank 2 4 10))

private def selectAddressPin : Block 12 :=
  Block.test (fun v => v 0 == some true) positivePin negativePin

def addressAndStep : Block 12 :=
  selectAddressPin.seq ((assignBank 6 3 10).seq
    ((appendGateAndCapture .conj).seq ((assignBank 2 6 10).seq
      ((clear 2).seq ((clear 3).seq ((clear 4).seq ((changeOne 1 (.push true)).seq (changeOne 0 .pop))))))))

def selectPinOrdinal (bit : Bool) (pin fresh : Nat) := if bit then pin else fresh

def negativePinGates (bit : Bool) (pin : Nat) : List (Gate Nat) :=
  if bit then [] else [.not pin]

def nextAndOrdinal (bit : Bool) (fresh : Nat) := if bit then fresh else fresh+1

def addressStepGates (bit : Bool) (pin fresh acc : Nat) : List (Gate Nat) :=
  negativePinGates bit pin ++ [.and acc (selectPinOrdinal bit pin fresh)]

def gateStream (gs : List (Gate Nat)) : Word := gs.flatMap numberedGateWord

private def selectionState (bit : Bool) (tail out : Word) (pin fresh acc : Nat) : Store 12 :=
  let middle := addressGateState (bit::tail) ((gateStream (negativePinGates bit pin)).reverse++out)
    pin (nextAndOrdinal bit fresh) acc
  let staged := put middle 4 (marks (selectPinOrdinal bit pin fresh))
  if bit then staged else put (put staged 2 (marks fresh)) 3 (marks pin)

private theorem selectAddressPin_runs (bit : Bool) (tail out : Word) (pin fresh acc : Nat) :
    ∃ t ≤ 14*pin+12*fresh+28,
      selectAddressPin.Run (addressGateState (bit::tail) out pin fresh acc) t
        (selectionState bit tail out pin fresh acc) := by
  let s := addressGateState (bit::tail) out pin fresh acc
  have firstBit : (tops s 0 == some true) = bit := by cases bit <;> rfl
  cases bit with
  | true =>
    let r := assignBank_runs 1 4 10 (by decide) (by decide) (by decide) s rfl
    have rate : 3*(s 4).length+1+(6*(s 1).length+2)+1 = 6*pin+4 := by
      rw [show s 4 = [] from rfl,show s 1 = marks pin from rfl,marks_len,List.length_nil]
      omega
    have next : put s 4 (s 1) = selectionState true tail out pin fresh acc := rfl
    have run := Block.test_yes (cond := fun v => v 0 == some true) (no := negativePin) firstBit r
    rw [rate,next] at run
    exact ⟨6*pin+4,by omega,run⟩
  | false =>
    let a := put s 3 (marks pin)
    have first := assignBank_runs 1 3 10 (by decide) (by decide) (by decide) s rfl
    simp only [show s 3 = [] from rfl,show s 1 = marks pin from rfl,marks_len,List.length_nil] at first
    obtain ⟨u,hu,second⟩ := appendGateAndCapture_runs .neg a pin 0 fresh rfl rfl rfl rfl rfl
    let b := put (put (put a 2 (marks fresh)) 8
      ((numberedGateWord (.not pin)).reverse++out)) 5 (marks (fresh+1))
    have third := assignBank_runs 2 4 10 (by decide) (by decide) (by decide) b rfl
    simp only [show b 4 = [] from rfl,show b 2 = marks fresh from rfl,marks_len,List.length_nil] at third
    have next : put b 4 (marks fresh) = selectionState false tail out pin fresh acc := by
      funext j
      fin_cases j <;> first | rfl | simp [b,a,s,put,selectionState,addressGateState,gateStream,negativePinGates]
    rw [next] at third
    change u ≤ 3*([] : Word).length+6*fresh+8*(pin+0)+20 at hu
    have run := Block.test_no (cond := fun v => v 0 == some true) (yes := positivePin) firstBit
      (Block.seq_run first (Block.seq_run second third))
    exact ⟨_,by simp only [List.length_nil] at hu ⊢; omega,run⟩

theorem addressAndStep_runs (bit : Bool) (tail out : Word) (pin fresh acc U : Nat)
    (pi : pin ≤ U) (fr : fresh+1 ≤ U) (ac : acc ≤ U) :
    ∃ t ≤ 100*(U+1),
      addressAndStep.Run (addressGateState (bit::tail) out pin fresh acc) t
        (addressGateState tail ((gateStream (addressStepGates bit pin fresh acc)).reverse++out)
          (pin+1) (nextAndOrdinal bit fresh+1) (nextAndOrdinal bit fresh)) := by
  let s := selectionState bit tail out pin fresh acc
  let sel := selectPinOrdinal bit pin fresh
  let new := nextAndOrdinal bit fresh
  let gs := gateStream (addressStepGates bit pin fresh acc)
  obtain ⟨u,hu,choose⟩ := selectAddressPin_runs bit tail out pin fresh acc
  have s6 : s 6 = marks acc := by cases bit <;> rfl
  have s4 : s 4 = marks sel := by cases bit <;> rfl
  have s5 : s 5 = marks new := by cases bit <;> rfl
  have s8 : s 8 = (gateStream (negativePinGates bit pin)).reverse++out := by cases bit <;> rfl
  have scratch (i : Bank 12) (h : i = 7 ∨ i = 9 ∨ i = 10) : s i = [] := by
    rcases h with rfl | rfl | rfl <;> cases bit <;> rfl
  have r := assignBank_runs 6 3 10 (by decide) (by decide) (by decide) s (scratch 10 (by decide))
  rw [s6,marks_len] at r
  let a := put s 3 (marks acc)
  let b := put (put (put a 2 (marks new)) 8 (gs.reverse++out)) 5 (marks (new+1))
  obtain ⟨v,hv,gate⟩ := appendGateAndCapture_runs .conj a acc sel new rfl
    ((put_other _ (by decide : (4 : Bank 12) ≠ 3) _).trans s4)
    ((put_other _ (by decide : (5 : Bank 12) ≠ 3) _).trans s5)
    ((put_other _ (by decide : (7 : Bank 12) ≠ 3) _).trans (scratch 7 (by decide)))
    ((put_other _ (by decide : (9 : Bank 12) ≠ 3) _).trans (scratch 9 (by decide)))
  have gate' : (appendGateAndCapture .conj).Run a v b := by
    have fmt : a 8 = (gateStream (negativePinGates bit pin)).reverse++out :=
      (put_other _ (by decide : (8 : Bank 12) ≠ 3) _).trans s8
    simpa only [b,fmt,gs,applyOpcode,addressStepGates,gateStream,List.flatMap_append,
      List.flatMap_cons,List.flatMap_nil,List.append_nil,List.reverse_append,List.append_assoc] using gate
  have take := assignBank_runs 2 6 10 (by decide) (by decide) (by decide) b
    (by cases bit <;> rfl)
  rw [show b 2 = marks new from by cases bit <;> rfl,show b 6 = marks acc from by cases bit <;> rfl,marks_len,marks_len] at take
  let c := put b 6 (marks new)
  let d := put c 2 []
  let e := put d 3 []
  let f := put e 4 []
  have clear₂ := clear_run 2 c
  have clear₃ := clear_run 3 d
  have clear₄ := clear_run 4 e
  rw [show c 2 = marks new from by cases bit <;> rfl,marks_len] at clear₂
  rw [show d 3 = marks acc from by cases bit <;> rfl,marks_len] at clear₃
  rw [show e 4 = marks sel from by cases bit <;> rfl,marks_len] at clear₄
  let g := put f 1 (marks (pin+1))
  have inc := changeOne_run (1 : Bank 12) (.push true) f
  have inc' : (changeOne 1 (.push true)).Run f 2 g := by
    have pin₁ : f 1 = marks pin := by cases bit <;> rfl
    simpa only [g,StackOp.apply,pin₁,marks_cons] using inc
  have pop := changeOne_run (0 : Bank 12) .pop g
  have final : put g 0 (StackOp.apply .pop (g 0)) =
      addressGateState tail (gs.reverse++out) (pin+1) (new+1) new := by
    funext j
    cases bit <;> fin_cases j <;> rfl
  rw [final] at pop
  have all := Block.seq_run choose (Block.seq_run r (Block.seq_run gate'
    (Block.seq_run take (Block.seq_run clear₂ (Block.seq_run clear₃
      (Block.seq_run clear₄ (Block.seq_run inc' pop)))))))
  refine ⟨_,?_,all⟩
  have sl : sel ≤ U := by cases bit <;> simp [sel,selectPinOrdinal] <;> omega
  have ne : new ≤ U := by change nextAndOrdinal bit fresh ≤ U; cases bit <;> simp [nextAndOrdinal] <;> omega
  have small₃ : (s 3).length ≤ U := by
    cases bit
    · rw [show s 3 = marks pin from rfl,marks_len]
      exact pi
    · exact Nat.zero_le _
  have small₂ : (a 2).length ≤ U := by
    cases bit
    · rw [show a 2 = marks fresh from rfl,marks_len]
      omega
    · exact Nat.zero_le _
  omega

def addressAndWalk : Block 12 := Block.loop (nonempty 0) addressAndStep

def addressWalkOutput : Word → Nat → Nat → Nat → List (Gate Nat) × Nat × Nat
  | [], _, fresh, acc => ([],fresh,acc)
  | bit::tail,pin,fresh,acc =>
    let new := nextAndOrdinal bit fresh
    let rest := addressWalkOutput tail (pin+1) (new+1) new
    (addressStepGates bit pin fresh acc++rest.1,rest.2.1,rest.2.2)

theorem addressAndWalk_runs (bits out : Word) (pin fresh acc U : Nat)
    (pins : pin+bits.length ≤ U) (free : fresh+2*bits.length ≤ U) (inAcc : acc ≤ U) :
    let ans := addressWalkOutput bits pin fresh acc
    ∃ t ≤ (100*(U+1)+1)*bits.length+1,
      addressAndWalk.Run (addressGateState bits out pin fresh acc) t
        (addressGateState [] ((gateStream ans.1).reverse++out) (pin+bits.length) ans.2.1 ans.2.2) := by
  induction bits generalizing out pin fresh acc with
  | nil =>
    simp only [List.length_nil,Nat.mul_zero,Nat.zero_add,Nat.add_zero,addressWalkOutput,gateStream,
      List.flatMap_nil,List.reverse_nil,List.nil_append]
    exact ⟨1,le_rfl,Block.loop_done rfl⟩
  | cons bit tail ih =>
    let new := nextAndOrdinal bit fresh
    have inc : new ≤ fresh+1 := by cases bit <;> simp [new,nextAndOrdinal]
    simp only [List.length_cons] at pins free
    have shorter : pin+1+tail.length ≤ U := by omega
    have fewer : new+1+2*tail.length ≤ U := by omega
    obtain ⟨u,hu,step⟩ := addressAndStep_runs bit tail out pin fresh acc U (by omega) (by omega) inAcc
    obtain ⟨v,hv,rest⟩ := ih ((gateStream (addressStepGates bit pin fresh acc)).reverse++out)
      (pin+1) (new+1) new shorter fewer (by omega)
    have all := Block.loop_step (show nonempty 0 (tops (addressGateState (bit::tail) out pin fresh acc)) =
      true from rfl) step rest
    have p : pin+1+tail.length = pin+(bit::tail).length := by simp only [List.length_cons]; omega
    refine ⟨u+v+1,?_,?_⟩
    · change _ ≤ (100*(U+1)+1)*(tail.length+1)+1
      rw [Nat.mul_succ (100*(U+1)+1) tail.length]
      omega
    · simpa only [p,addressWalkOutput,new,gateStream,List.flatMap_append,List.reverse_append,List.append_assoc]
        using all

#print axioms addressAndWalk_runs

end WidthPaper.ReductionComplete.Normalize

