import AddressXorStep
import AddressGateCount
import AddressCounterTrace
import DenseBridgeBanks

set_option autoImplicit false

namespace WidthPaper.ReductionComplete.Normalize

open ReadTwo FinalHard.Blocks StackWire CNFCompiler

private abbrev g := firstBanks 12 12
private abbrev a := nextBanks 12 12

def exclusionStore (address mask : Word) (pin acc : Nat) : Store 12 := fun j =>
  if j = 0 then address else if j = 1 then mask else if j = 3 then marks pin
  else if j = 4 then marks acc else []

def xorRowsStore (address mask stream : Word) (pin fresh acc : Nat) : Store 26 :=
  twoStores (addressGateState [] stream 0 fresh 0) (exclusionStore address mask pin acc)

private def emitAcceptedAddress : Block 26 :=
  (copyForward (a 0) (g 0) (a 7)).seq
    ((copyForward (a 3) (g 1) (a 7)).seq
      ((liftBlock g emitAddressEquality).seq
        ((copyForward (a 4) (g 0) (a 7)).seq
          ((liftBlock g emitAddressXor).seq
            ((assignBank (g 6) (a 4) (a 7)).seq ((clear (g 1)).seq (clear (g 6))))))))

private def addressXorEvent (bits : Word) (pin fresh acc : Nat) : List (Gate Nat) × Nat × Nat :=
  let test := addressEqualityOutput bits pin fresh
  (test.1++[Gate.xor acc test.2.2],test.2.1+1,test.2.1)

private theorem emitAcceptedAddress_runs (bits flags out : Word) (pin fresh acc U : Nat)
    (p : pin+bits.length ≤ U) (f : fresh+2*bits.length+2 ≤ U) (c : acc ≤ U) :
    let event := addressXorEvent bits pin fresh acc
    ∃ t ≤ (100*(U+1)+1)*bits.length+500*(U+1),
      emitAcceptedAddress.Run (xorRowsStore bits flags out pin fresh acc) t
        (xorRowsStore bits flags ((gateStream event.1).reverse++out) pin event.2.1 event.2.2) := by
  dsimp only
  let right := exclusionStore bits flags pin acc
  let left := addressGateState [] out 0 fresh 0
  let m := put left 0 bits
  let ready := addressGateState bits out pin fresh 0
  have bitCopy := copyForward_runs (a 0) (g 0) (a 7) (bank_groups_disjoint _ _).symm
    (by decide) (bank_groups_disjoint _ _) (twoStores left right) rfl
  simp only [twoStores_right,twoStores_left,twoStores_put_first,
    show right 0 = bits from rfl,show left 0 = [] from rfl,List.append_nil] at bitCopy
  have pinCopy := copyForward_runs (a 3) (g 1) (a 7) (bank_groups_disjoint _ _).symm
    (by decide) (bank_groups_disjoint _ _) (twoStores m right) rfl
  simp only [twoStores_right,twoStores_left,twoStores_put_first,
    show right 3 = marks pin from rfl,show m 1 = [] from rfl,List.append_nil,marks_len] at pinCopy
  have readyEq : put m 1 (marks pin) = ready := by
    funext j
    fin_cases j <;> rfl
  rw [readyEq] at pinCopy
  obtain ⟨u,hu,test⟩ := emitAddressEquality_runs bits out pin fresh 0 U p (by omega)
  let done := addressEqualityOutput bits pin fresh
  let wire := (gateStream done.1).reverse++out
  let next := done.2.1
  let eqReg := done.2.2
  let ended := addressGateState [] wire (pin+bits.length) next eqReg
  have walked := lift_first_run right test
  have oldCopy := copyForward_runs (a 4) (g 0) (a 7) (bank_groups_disjoint _ _).symm
    (by decide) (bank_groups_disjoint _ _) (twoStores ended right) rfl
  simp only [twoStores_right,twoStores_left,twoStores_put_first,
    show right 4 = marks acc from rfl,show ended 0 = [] from rfl,List.append_nil,marks_len] at oldCopy
  obtain ⟨v,hv,xor⟩ := emitAddressXor_runs wire (pin+bits.length) next acc eqReg
  let finalWire := (numberedGateWord (.xor acc eqReg)).reverse++wire
  let outLeft := addressGateState [] finalWire (pin+bits.length) (next+1) next
  have combined := lift_first_run right xor
  have retain := assignBank_runs (g 6) (a 4) (a 7) (bank_groups_disjoint _ _)
    (bank_groups_disjoint _ _) (by decide) (twoStores outLeft right) rfl
  simp only [twoStores_right,twoStores_left,twoStores_put_next,show outLeft 6 = marks next from rfl,
    show right 4 = marks acc from rfl,marks_len] at retain
  let r' := exclusionStore bits flags pin next
  have fmt : put right 4 (marks next) = r' := by
    funext j
    fin_cases j <;> rfl
  rw [fmt] at retain
  let t := put outLeft 1 []
  have erasePin := clear_run (g 1) (twoStores outLeft r')
  simp only [twoStores_left,twoStores_put_first,show outLeft 1 = marks (pin+bits.length) from rfl,
    marks_len] at erasePin
  have eraseOld := clear_run (g 6) (twoStores t r')
  simp only [twoStores_left,twoStores_put_first,show t 6 = marks next from rfl,marks_len] at eraseOld
  have target : put t 6 [] = addressGateState [] finalWire 0 (next+1) 0 := by
    funext j
    fin_cases j <;> rfl
  rw [target] at eraseOld
  have output : finalWire = (gateStream (addressXorEvent bits pin fresh acc).1).reverse++out := by
    simp only [finalWire,wire,eqReg,done,addressXorEvent,gateStream,List.flatMap_append,
      List.flatMap_cons,List.flatMap_nil,List.append_nil,List.reverse_append,List.append_assoc]
  have run := Block.seq_run bitCopy (Block.seq_run pinCopy (Block.seq_run walked
    (Block.seq_run oldCopy (Block.seq_run combined (Block.seq_run retain
      (Block.seq_run erasePin eraseOld))))))
  rw [output] at run
  obtain ⟨len,bound,reg⟩ := addressEqualityOutput_count bits pin fresh
  change eqReg ≤ next at reg
  change next = fresh+done.1.length at len
  change done.1.length ≤ 2*bits.length+1 at bound
  change v ≤ 50*(next+acc+eqReg+1) at hv
  change u ≤ 15*fresh+3*0+24+((100*(U+1)+1)*bits.length+1) at hu
  refine ⟨_,?_,run⟩
  omega

private def xorVisit : Block 26 :=
  (Block.test (fun top => top (a 1) == some true) emitAcceptedAddress Block.skip).seq
    ((changeOne (a 1) .pop).seq (liftBlock a incrementAddress))

def emitAddressXors : Block 26 := Block.loop (nonempty (a 1)) xorVisit

private theorem exclusionIncrement_runs (bits mask : Word) (pin acc : Nat) :
    ∃ t ≤ 6*bits.length+8, incrementAddress.Run (exclusionStore bits mask pin acc) t
      (exclusionStore (bumpAddressBits bits) mask pin acc) := by
  let s := exclusionStore bits mask pin acc
  obtain ⟨u,hu,h⟩ := incrementAddress_runs s bits rfl rfl
  have eq : put s 0 (bumpAddressBits bits) = exclusionStore (bumpAddressBits bits) mask pin acc := by
    funext j
    fin_cases j <;> rfl
  rw [eq] at h
  exact ⟨u,hu,h⟩

def xorRowsEmit (bits mask : Word) (pin fresh acc : Nat) : List (Gate Nat) × Nat × Nat :=
  match mask with
  | [] => ([],fresh,acc)
  | flag::tail =>
    let j := if flag then addressXorEvent bits pin fresh acc else ([],fresh,acc)
    let suffix := xorRowsEmit (bumpAddressBits bits) tail pin j.2.1 j.2.2
    (j.1++suffix.1,suffix.2.1,suffix.2.2)

private theorem xorVisit_runs (bits mask out : Word) (flag : Bool) (pin fresh acc U : Nat)
    (p : pin+bits.length ≤ U) (f : fresh+2*bits.length+2 ≤ U) (c : acc ≤ U) :
    let event := if flag then addressXorEvent bits pin fresh acc else ([],fresh,acc)
    ∃ t ≤ (100*(U+1)+7)*bits.length+500*(U+1)+12,
      xorVisit.Run (xorRowsStore bits (flag::mask) out pin fresh acc) t
        (xorRowsStore (bumpAddressBits bits) mask ((gateStream event.1).reverse++out) pin event.2.1 event.2.2) := by
  dsimp only
  let ev := if flag then addressXorEvent bits pin fresh acc else ([],fresh,acc)
  let O := (gateStream ev.1).reverse++out
  have chose : ∃ u ≤ (100*(U+1)+1)*bits.length+500*(U+1)+1,
      (Block.test (fun top => top (a 1) == some true) emitAcceptedAddress Block.skip).Run
        (xorRowsStore bits (flag::mask) out pin fresh acc) u
        (xorRowsStore bits (flag::mask) O pin ev.2.1 ev.2.2) := by
    cases flag
    · exact ⟨2,by omega,Block.test_no rfl (Block.skip_run _)⟩
    · obtain ⟨u,hu,run⟩ := emitAcceptedAddress_runs bits (true::mask) out pin fresh acc U p f c
      exact ⟨u+1,by omega,Block.test_yes rfl run⟩
  obtain ⟨u,hu,choose⟩ := chose
  let l := addressGateState [] O 0 ev.2.1 0
  let r := exclusionStore bits (flag::mask) pin ev.2.2
  have pop := changeOne_run (a 1) .pop (twoStores l r)
  simp only [StackOp.apply,twoStores_right,twoStores_put_next,
    show r 1 = flag::mask from rfl,List.tail_cons] at pop
  have walked : put r 1 mask = exclusionStore bits mask pin ev.2.2 := by
    funext j
    fin_cases j <;> rfl
  rw [walked] at pop
  obtain ⟨v,hv,inc⟩ := exclusionIncrement_runs bits mask pin ev.2.2
  have run := Block.seq_run choose (Block.seq_run pop (lift_next_run l inc))
  refine ⟨u+(2+v),?_,run⟩
  rw [show 100*(U+1)+7 = (100*(U+1)+1)+6 by omega,
    Nat.add_mul (100*(U+1)+1) 6 bits.length]
  omega

private theorem addressCounter_length (bits : Word) : (bumpAddressBits bits).length = bits.length := by
  induction bits with
  | nil => rfl
  | cons d ds ih => cases d <;> simp [bumpAddressBits,ih]

theorem emitAddressXors_runs (bits mask out : Word) (pin fresh acc U : Nat)
    (p : pin+bits.length ≤ U) (f : fresh+(2*bits.length+2)*mask.length ≤ U) (c : acc ≤ U) :
    let result := xorRowsEmit bits mask pin fresh acc
    ∃ t ≤ ((100*(U+1)+7)*bits.length+500*(U+1)+13)*mask.length+1,
      emitAddressXors.Run (xorRowsStore bits mask out pin fresh acc) t
        (xorRowsStore ((List.range mask.length).foldl (fun q _ => bumpAddressBits q) bits) []
          ((gateStream result.1).reverse++out) pin result.2.1 result.2.2) := by
  induction mask generalizing bits out fresh acc with
  | nil =>
    simpa only [List.length_nil,Nat.mul_zero,Nat.zero_add,List.range_zero,List.foldl_nil,xorRowsEmit,
      gateStream,List.flatMap_nil,List.reverse_nil,List.nil_append] using
      (show ∃ t ≤ 1, emitAddressXors.Run (xorRowsStore bits [] out pin fresh acc) t
        (xorRowsStore bits [] out pin fresh acc) from ⟨1,le_rfl,Block.loop_done rfl⟩)
  | cons flag tail ih =>
    let w := bits.length
    let K := 2*w+2
    let step := if flag then addressXorEvent bits pin fresh acc else ([],fresh,acc)
    let air := bumpAddressBits bits
    have budget : fresh+K*tail.length+K ≤ U := by
      simpa only [List.length_cons,Nat.mul_succ,Nat.add_assoc,K,w] using f
    have on : fresh+2*bits.length+2 ≤ U := by dsimp only [K,w] at budget; omega
    obtain ⟨u,hu,head⟩ := xorVisit_runs bits tail out flag pin fresh acc U p on c
    have cap : step.2.1 ≤ fresh+K ∧ step.2.2 ≤ U := by
      cases flag
      · exact ⟨Nat.le_add_right ..,c⟩
      · obtain ⟨add,count,reg⟩ := addressEqualityOutput_count bits pin fresh
        change (addressEqualityOutput bits pin fresh).2.1+1 ≤ fresh+K ∧
          (addressEqualityOutput bits pin fresh).2.1 ≤ U
        dsimp only [K,w]
        omega
    have airLen : air.length = bits.length := addressCounter_length bits
    have pinCap : pin+air.length ≤ U := by rwa [airLen]
    have tickCap : step.2.1+(2*air.length+2)*tail.length ≤ U := by
      rw [airLen]
      change step.2.1+K*tail.length ≤ U
      have h := cap.1
      omega
    obtain ⟨v,hv,rest⟩ := ih air ((gateStream step.1).reverse++out)
      step.2.1 step.2.2 pinCap tickCap cap.2
    have guard : nonempty (a 1) (tops (xorRowsStore bits (flag::tail) out pin fresh acc)) = true := rfl
    have run := Block.loop_step guard head rest
    have shift (n : Nat) :
        advanceAddress n air = advanceAddress (n+1) bits := by
      induction n with
      | zero => rfl
      | succ n ih => exact congrArg bumpAddressBits ih
    have addr : (List.range (flag::tail).length).foldl (fun q _ => bumpAddressBits q) bits =
        (List.range tail.length).foldl (fun q _ => bumpAddressBits q) air := by
      rw [foldAdvanceAddress,foldAdvanceAddress,List.length_cons,shift]
    refine ⟨u+v+1,?_,?_⟩
    · rw [airLen] at hv
      change _ ≤ ((100*(U+1)+7)*bits.length+500*(U+1)+13)*(tail.length+1)+1
      rw [Nat.mul_succ ((100*(U+1)+7)*bits.length+500*(U+1)+13) tail.length]
      omega
    · simpa only [xorRowsEmit,addr,step,air,gateStream,List.flatMap_append,List.reverse_append,List.append_assoc]
        using run

#print axioms emitAddressXors_runs

end WidthPaper.ReductionComplete.Normalize

