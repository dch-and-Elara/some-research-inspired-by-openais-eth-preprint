import CanonicalTraceIntegration
import ReadTwoIdRange

set_option autoImplicit false

namespace WidthPaper.ReductionComplete.DenseOrder

open ReadTwo

/-- Compare two already loaded original ID digit stacks. The next
normalization block can put these stacks where its enclosing loop needs
them. Time depends only on the smaller digit width. -/
theorem unsigned_compare (tail : Word) (a b : Nat) :
    StackIdRange.machine.Runs
      (StackIdRange.frame 0 tail [] (StackHeader.payload a) (StackHeader.payload b))
      (min (StackHeader.payload a).length (StackHeader.payload b).length+2)
      [decide (a < b)] := by
  have h := StackIdRange.stack_compare_canonical tail (StackHeader.payload a)
    (StackHeader.payload b) (StackCanonical.payload_canonical _) (StackCanonical.payload_canonical _)
  simpa only [StackHeader.payload,toDigits_read] using h

/-- Select exactly the operand direction needed by the paper's
signed, one-based ordering. The sign cases require only finite
control, and same-sign comparisons use the verified digit scan. -/
def precedes {n : Nat} (a b : Literal n) : Bool :=
  match a.sign,b.sign with
  | false,true => true
  | true,false => false
  | true,true => StackIdRange.less (false,false)
      (StackHeader.payload a.index.val) (StackHeader.payload b.index.val)
  | false,false => StackIdRange.less (false,false)
      (StackHeader.payload b.index.val) (StackHeader.payload a.index.val)

theorem precedes_exact {n : Nat} (a b : Literal n) :
    precedes a b = decide (CNFTrace.signed a < CNFTrace.signed b) := by
  have key (i j : Nat) : StackIdRange.less (false,false) (StackHeader.payload i)
        (StackHeader.payload j) = decide (i < j) := by
    rw [StackIdRange.less_correct _ _ (StackCanonical.payload_canonical _) (StackCanonical.payload_canonical _)]
    simp only [StackHeader.payload,toDigits_read]
  cases sa : a.sign <;> cases sb : b.sign <;>
    simp only [precedes,CNFTrace.signed,sa,sb,if_true,Bool.false_eq_true,if_false,key]
  · apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    omega
  · exact (decide_eq_true (by omega)).symm
  · exact (decide_eq_false (by omega)).symm
  · apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    omega

#print axioms unsigned_compare
#print axioms precedes_exact

end WidthPaper.ReductionComplete.DenseOrder

