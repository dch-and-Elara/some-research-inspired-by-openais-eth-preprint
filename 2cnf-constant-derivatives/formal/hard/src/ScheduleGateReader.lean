import ScheduleGate
import AddressSlotOrder

set_option autoImplicit false

namespace WidthPaper.ReductionComplete.Normalize

open ReadTwo CNFCompiler FinalHard.Blocks StackWire

def gateReaderStore (wire : Word) (outside : Store 12) : Store 12 :=
  put (put (put (put outside 0 wire) 3 []) 4 []) 13 []

private def readHeadPair : Block 12 := (takeSign 13).seq (takeSign 13)

private def readArg₁ : Block 12 := readTagAt 0 2 3 (by decide) (by decide) (by decide)
private def readArg₂ : Block 12 := readTagAt 0 2 4 (by decide) (by decide) (by decide)

private def writeGateTag (first second : Bool) : Block 12 :=
  (changeOne 13 (.push first)).seq (changeOne 13 (.push second))

private def readGateBody (bits : Word) : Block 12 :=
  let second := bits.headD false
  let first := bits.tail.headD false
  (writeGateTag first second).seq
    (if first then readArg₁.seq readArg₂ else if second then readArg₁ else takeSign 13)

def readNumberedGate : Block 12 := readHeadPair.seq (branchFlags 13 2 readGateBody)

private theorem writeGateTag_runs (first second : Bool) (q : Store 12) :
    (writeGateTag first second).Run q 4 (put q 13 (second::first::q 13)) := by
  have a := changeOne_run (13 : Bank 12) (.push first) q
  let z := put q 13 (first::q 13)
  have b := changeOne_run (13 : Bank 12) (.push second) z
  have tail : put z 13 (StackOp.apply (.push second) (z 13)) = put q 13 (second::first::q 13) := by
    change put z 13 (second::z 13) = _
    rw [show z 13 = first::q 13 from put_here ..]
    exact put_again ..
  rw [tail] at b
  exact Block.seq_run a b

private theorem readHeadPair_runs (q : Store 12) (first second : Bool) (w : Word)
    (src : q 0 = first::second::w) (empty : q 13 = []) :
    readHeadPair.Run q 4 (put (put q 0 w) 13 [second,first]) := by
  have a := takeSign_runs 13 (by decide) q first (second::w) src
  let m := put (put q 0 (second::w)) 13 (first::q 13)
  have b := takeSign_runs 13 (by decide) m second w rfl
  have e : put (put m 0 w) 13 (second::m 13) = put (put q 0 w) 13 [second,first] := by
    funext j
    fin_cases j <;> first | rfl | exact congrArg (fun xs => second::first::xs) empty
  rw [e] at b
  exact Block.seq_run a b

def gateReadTag : Gate Nat → Word
  | .const v => [v,false,false]
  | .not _ => [true,false]
  | .and _ _ => [false,true]
  | .xor _ _ => [true,true]

def gateOperandA : Gate Nat → Nat
  | .const _ => 0
  | .not a | .and a _ | .xor a _ => a

def gateOperandB : Gate Nat → Nat
  | .and _ b | .xor _ b => b
  | .const _ | .not _ => 0

def decodedGateStore (g : Gate Nat) (wire : Word) (outside : Store 12) : Store 12 :=
  put (put (put (gateReaderStore wire outside) 3 (marks (gateOperandA g))) 4 (marks (gateOperandB g))) 13
    (gateReadTag g)

private theorem decodeConst (v : Bool) (w : Word) (q : Store 12) :
    (readGateBody [false,false]).Run (gateReaderStore (v::w) q) 6
      (decodedGateStore (.const v) w q) := by
  let s := gateReaderStore (v::w) q
  let mid := put s 13 [false,false]
  have a := writeGateTag_runs false false s
  have fmt₁ : false::false::s 13 = [false,false] := rfl
  rw [fmt₁] at a
  have b := takeSign_runs 13 (by decide) mid v w rfl
  have fmt₂ : put (put mid 0 w) 13 (v::mid 13) = decodedGateStore (.const v) w q := by
    funext j
    fin_cases j <;> rfl
  rw [fmt₂] at b
  exact Block.seq_run a b

private theorem decodeNot (n : Nat) (w : Word) (q : Store 12) :
    (readGateBody [true,false]).Run (gateReaderStore (ordinalField n++w) q) (2*n+6)
      (decodedGateStore (.not n) w q) := by
  let s := gateReaderStore (ordinalField n++w) q
  let mid := put s 13 [true,false]
  have a := writeGateTag_runs false true s
  rw [show true::false::s 13 = [true,false] from rfl] at a
  have b := readTagAt_runs 0 2 3 (by decide) (by decide) (by decide) mid (marks n) w rfl
  have fmt : put (put mid 0 w) 3 ((marks n).reverse++mid 3) = decodedGateStore (.not n) w q := by
    rw [marks_rev,show mid 3 = [] from rfl,List.append_nil]
    funext j
    fin_cases j <;> rfl
  rw [fmt,marks_len] at b
  have r := Block.seq_run a b
  have time : 4+(2*n+2) = 2*n+6 := by omega
  rw [time] at r
  exact r

private theorem decodeBinary (xor : Bool) (a b : Nat) (w : Word) (q : Store 12) :
    let gate := if xor then Gate.xor a b else Gate.and a b
    (readGateBody [xor,true]).Run (gateReaderStore (ordinalField a++ordinalField b++w) q)
      (2*(a+b)+8) (decodedGateStore gate w q) := by
  dsimp only
  let s := gateReaderStore (ordinalField a++ordinalField b++w) q
  let mid := put s 13 [xor,true]
  have pre := writeGateTag_runs true xor s
  rw [show xor::true::s 13 = [xor,true] from rfl] at pre
  have h₁ : mid 0 = StackLookup.field (marks a) ++ (ordinalField b++w) := by
    change ordinalField a++ordinalField b++w = _
    rw [List.append_assoc]
    rfl
  have first := readTagAt_runs 0 2 3 (by decide) (by decide) (by decide) mid (marks a)
    (ordinalField b++w) h₁
  let z := put (put mid 0 (ordinalField b++w)) 3 (marks a)
  rw [marks_rev,marks_len,show mid 3 = [] from rfl,List.append_nil] at first
  have second := readTagAt_runs 0 2 4 (by decide) (by decide) (by decide) z (marks b) w rfl
  have fmt : put (put z 0 w) 4 ((marks b).reverse++z 4) =
      decodedGateStore (if xor then .xor a b else .and a b) w q := by
    rw [marks_rev,show z 4 = [] from rfl,List.append_nil]
    funext j
    cases xor <;> fin_cases j <;> rfl
  rw [fmt,marks_len] at second
  have joined := Block.seq_run pre (Block.seq_run first second)
  have time : 4+(2*a+2+(2*b+2)) = 2*(a+b)+8 := by omega
  rw [time] at joined
  cases xor <;> exact joined

theorem readNumberedGate_runs (g : Gate Nat) (suffix : Word) (q : Store 12) :
    ∃ t ≤ 2*(gateOperandA g+gateOperandB g)+18,
      readNumberedGate.Run (gateReaderStore (numberedGateWord g++suffix) q) t
        (decodedGateStore g suffix q) := by
  have assemble (first second : Bool) (w : Word) (t : Nat) (h :
      (readGateBody [second,first]).Run (gateReaderStore w q) t (decodedGateStore g suffix q)) :
      readNumberedGate.Run (gateReaderStore (first::second::w) q) (4+(6+t))
        (decodedGateStore g suffix q) := by
    let s := gateReaderStore (first::second::w) q
    let z := put (put s 0 w) 13 [second,first]
    have a := readHeadPair_runs s first second w rfl rfl
    have restore : put z 13 [] = gateReaderStore w q := by
      funext j
      fin_cases j <;> rfl
    have changeState : (readGateBody [second,first]).Run (put z 13 []) t (decodedGateStore g suffix q) := restore ▸ h
    have b := branchFlags_runs 13 [second,first] [] z _ rfl readGateBody t changeState
    exact Block.seq_run a b
  cases g with
  | const v => exact ⟨16,by change 16 ≤ 18; decide,assemble false false _ 6 (decodeConst v suffix q)⟩
  | not a => exact ⟨_,by simp [gateOperandA,gateOperandB]; omega,assemble false true _ _ (decodeNot a suffix q)⟩
  | and a b =>
    simpa only [numberedGateWord,gateOpcodeBits,List.cons_append,List.nil_append,List.append_assoc] using
      (show ∃ t ≤ 2*(a+b)+18, readNumberedGate.Run
        (gateReaderStore (true::false::(ordinalField a++ordinalField b++suffix)) q) t
        (decodedGateStore (.and a b) suffix q) from
          ⟨4+(6+(2*(a+b)+8)),by omega,assemble true false _ _ (decodeBinary false a b suffix q)⟩)
  | xor a b =>
    simpa only [numberedGateWord,gateOpcodeBits,List.cons_append,List.nil_append,List.append_assoc] using
      (show ∃ t ≤ 2*(a+b)+18, readNumberedGate.Run
        (gateReaderStore (true::true::(ordinalField a++ordinalField b++suffix)) q) t
        (decodedGateStore (.xor a b) suffix q) from
          ⟨4+(6+(2*(a+b)+8)),by omega,assemble true true _ _ (decodeBinary true a b suffix q)⟩)

#print axioms readNumberedGate_runs

end WidthPaper.ReductionComplete.Normalize
