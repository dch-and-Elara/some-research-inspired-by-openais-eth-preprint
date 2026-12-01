import AddressSlotOutput
import DenseCollectKeys

set_option autoImplicit false

namespace WidthPaper.ReductionComplete.Normalize

open ReadTwo FinalHard.Blocks StackWire CNFCompiler

inductive GateOpcode
  | const (value : Bool)
  | neg
  | conj
  | xor

def gateOpcodeBits : GateOpcode → Word
  | .const v => [false,false,v]
  | .neg => [false,true]
  | .conj => [true,false]
  | .xor => [true,true]

def ordinalField (i : Nat) : Word := StackLookup.field (marks i)

def numberedGateWord : Gate Nat → Word
  | .const b => gateOpcodeBits (.const b)
  | .not a => gateOpcodeBits .neg ++ ordinalField a
  | .and a b => gateOpcodeBits .conj ++ ordinalField a ++ ordinalField b
  | .xor a b => gateOpcodeBits .xor ++ ordinalField a ++ ordinalField b

private def appendLiteralBits : Word → Block 12
  | [] => Block.skip
  | b::bs => (changeOne 8 (.push b)).seq (appendLiteralBits bs)

private theorem appendLiteralBits_runs (xs : Word) (s : Store 12) :
    (appendLiteralBits xs).Run s (2*xs.length+1) (put s 8 (xs.reverse++s 8)) := by
  induction xs generalizing s with
  | nil => simpa only [appendLiteralBits,List.length_nil,Nat.mul_zero,Nat.zero_add,
      List.reverse_nil,List.nil_append,put_same] using Block.skip_run s
  | cons b bs ih =>
    let m := put s 8 (b::s 8)
    have a := changeOne_run (8 : Bank 12) (.push b) s
    have all := Block.seq_run a (ih m)
    have t : 2+(2*bs.length+1) = 2*(b::bs).length+1 := by
      simp only [List.length_cons]
      omega
    simpa only [appendLiteralBits,t,m,StackOp.apply,put_here,put_again,List.reverse_cons,
      List.append_assoc,List.singleton_append] using all

private def gateArg (src : Bank 12) : Block 12 :=
  (copyForward src 7 9).seq (emitKeyAt 7 8 9 (by decide) (by decide) (by decide))

private theorem gateArg_runs (src : Bank 12) (s : Store 12) (i : Nat)
    (h : s src = marks i) (d₁ : src ≠ 7) (d₂ : src ≠ 9)
    (clear₇ : s 7 = []) (clear₉ : s 9 = []) :
    (gateArg src).Run s (8*i+4) (put s 8 ((ordinalField i).reverse++s 8)) := by
  let q := put s 7 (marks i)
  have a := copyForward_runs src 7 9 d₁ d₂ (by decide) s clear₉
  rw [h,clear₇,List.append_nil,marks_len] at a
  have b := emitKeyAt_runs (7 : Bank 12) 8 9 (by decide) (by decide) (by decide) q
  rw [show q 7 = marks i from put_here ..,show q 8 = s 8 from rfl,marks_len] at b
  have eq : put (put q 7 []) 8 ((StackLookup.field (marks i)).reverse++s 8) =
      put s 8 ((ordinalField i).reverse++s 8) := by
    simp only [q,put_again,← clear₇,put_same,ordinalField]
  rw [eq] at b
  have c := Block.seq_run a b
  have t : 6*i+2+(2*i+2) = 8*i+4 := by omega
  simpa only [gateArg,t] using c

/-- Appends the chosen physical gate record and advances the next-register
ordinal held in bank 5. The operand ordinals remain available in 3 and 4. -/
def appendNumberedGate (op : GateOpcode) : Block 12 :=
  let args := match op with
    | .const _ => Block.skip
    | .neg => gateArg 3
    | .conj | .xor => (gateArg 3).seq (gateArg 4)
  (appendLiteralBits (gateOpcodeBits op)).seq (args.seq (changeOne 5 (.push true)))

def applyOpcode (op : GateOpcode) (a b : Nat) : Gate Nat :=
  match op with
  | .const v => .const v
  | .neg => .not a
  | .conj => .and a b
  | .xor => .xor a b

theorem appendNumberedGate_runs (op : GateOpcode) (s : Store 12) (a b fresh : Nat)
    (arg₁ : s 3 = marks a) (arg₂ : s 4 = marks b) (counter : s 5 = marks fresh)
    (z₇ : s 7 = []) (z₉ : s 9 = []) :
    ∃ t ≤ 8*(a+b)+17, (appendNumberedGate op).Run s t
      (put (put s 8 ((numberedGateWord (applyOpcode op a b)).reverse++s 8)) 5 (marks (fresh+1))) := by
  let key := gateOpcodeBits op
  let q := put s 8 (key.reverse++s 8)
  let u := put q 8 ((ordinalField a).reverse++q 8)
  have begin := appendLiteralBits_runs key s
  have match₁ : q 3 = marks a := (put_other _ (by decide : (3 : Bank 12) ≠ 8) _).trans arg₁
  have clear₇ : q 7 = [] := (put_other _ (by decide : (7 : Bank 12) ≠ 8) _).trans z₇
  have clear₉ : q 9 = [] := (put_other _ (by decide : (9 : Bank 12) ≠ 8) _).trans z₉
  have left := gateArg_runs 3 q a match₁ (by decide) (by decide) clear₇ clear₉
  have right := gateArg_runs 4 u b
    ((put_other _ (by decide : (4 : Bank 12) ≠ 8) _).trans
      ((put_other _ (by decide : (4 : Bank 12) ≠ 8) _).trans arg₂))
    (by decide) (by decide)
    ((put_other _ (by decide : (7 : Bank 12) ≠ 8) _).trans clear₇)
    ((put_other _ (by decide : (9 : Bank 12) ≠ 8) _).trans clear₉)
  have increment (w : Word) :
      (changeOne 5 (.push true)).Run (put s 8 w) 2 (put (put s 8 w) 5 (marks (fresh+1))) := by
    have field : put s 8 w 5 = marks fresh := (put_other _ (by decide : (5 : Bank 12) ≠ 8) _).trans counter
    simpa only [StackOp.apply,field,marks_cons] using changeOne_run 5 (.push true) (put s 8 w)
  have U : u = put s 8 ((ordinalField a).reverse++key.reverse++s 8) := by
    simp only [u,q,put_here,put_again,List.append_assoc]
  have W : put u 8 ((ordinalField b).reverse++u 8) =
      put s 8 ((ordinalField b).reverse++(ordinalField a).reverse++key.reverse++s 8) := by
    simp only [U,put_here,put_again,List.append_assoc]
  cases op with
  | const value =>
    exact ⟨10,by omega,Block.seq_run begin (Block.seq_run (Block.skip_run q) (increment _))⟩
  | neg =>
    change (gateArg 3).Run q (8*a+4) u at left
    rw [U] at left
    refine ⟨5+(8*a+4+2),by omega,?_⟩
    simpa only [appendNumberedGate,applyOpcode,numberedGateWord,List.reverse_append,List.append_assoc]
      using Block.seq_run begin (Block.seq_run left (increment _))
  | conj =>
    rw [W] at right
    refine ⟨5+((8*a+4+(8*b+4))+2),by omega,?_⟩
    simpa only [appendNumberedGate,applyOpcode,numberedGateWord,List.reverse_append,List.append_assoc]
      using Block.seq_run begin (Block.seq_run (Block.seq_run left right) (increment _))
  | xor =>
    rw [W] at right
    refine ⟨5+((8*a+4+(8*b+4))+2),by omega,?_⟩
    simpa only [appendNumberedGate,applyOpcode,numberedGateWord,List.reverse_append,List.append_assoc]
      using Block.seq_run begin (Block.seq_run (Block.seq_run left right) (increment _))

#print axioms appendNumberedGate_runs

end WidthPaper.ReductionComplete.Normalize

