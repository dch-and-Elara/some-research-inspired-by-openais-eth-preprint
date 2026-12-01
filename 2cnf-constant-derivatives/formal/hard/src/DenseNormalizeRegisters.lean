import DenseCompareBlock
import DenseStackPlacement
import DenseClauseFields

set_option autoImplicit false

namespace WidthPaper.ReductionComplete.Normalize

open FinalHard.Blocks ReadTwo StackWire

private def banks3 (a b c : Bank 12) : Bank 1 → Bank 12 := ![a,b,c]

def three (a b c : Bank 12) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) :
    Bank 1 ↪ Bank 12 :=
  ⟨banks3 a b c,by
    intro i j h
    fin_cases i <;> fin_cases j <;> first
    | rfl
    | exact (ab h).elim
    | exact (ab h.symm).elim
    | exact (ac h).elim
    | exact (ac h.symm).elim
    | exact (bc h).elim
    | exact (bc h.symm).elim⟩

@[simp] theorem three_0 (a b c : Bank 12) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) :
    three a b c ab ac bc 0 = a := rfl
@[simp] theorem three_1 (a b c : Bank 12) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) :
    three a b c ab ac bc 1 = b := rfl
@[simp] theorem three_2 (a b c : Bank 12) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) :
    three a b c ab ac bc 2 = c := rfl

theorem on_three (a b c : Bank 12) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (s : Store 12) (x y z : Word) :
    liftStore (three a b c ab ac bc) s (keyStore x y z) = put (put (put s a x) b y) c z := by
  funext j
  by_cases ha : j = a
  · subst j
    have loc : location (three a b c ab ac bc) a = some 0 := location_image (three a b c ab ac bc) 0
    rw [show liftStore (three a b c ab ac bc) s (keyStore x y z) a = x by simp [liftStore,loc,keyStore]]
    simp [put,ab,ac]
  by_cases hb : j = b
  · subst j
    have loc : location (three a b c ab ac bc) b = some 1 := location_image (three a b c ab ac bc) 1
    rw [show liftStore (three a b c ab ac bc) s (keyStore x y z) b = y by simp [liftStore,loc,keyStore]]
    simp [put,bc]
  by_cases hc : j = c
  · subst j
    have loc : location (three a b c ab ac bc) c = some 2 := location_image (three a b c ab ac bc) 2
    rw [show liftStore (three a b c ab ac bc) s (keyStore x y z) c = z by simp [liftStore,loc,keyStore]]
    simp [put]
  cases hloc : location (three a b c ab ac bc) j with
  | none => simp [liftStore,hloc,put,ha,hb,hc]
  | some i =>
    have he := location_some (three a b c ab ac bc) hloc
    fin_cases i <;> simp_all

def readTagAt (input saved result : Bank 12) (is : input ≠ saved)
    (ir : input ≠ result) (sr : saved ≠ result) : Block 12 :=
  liftBlock (three input saved result is ir sr) readKey

theorem readTagAt_runs (input saved result : Bank 12) (is : input ≠ saved)
    (ir : input ≠ result) (sr : saved ≠ result) (s : Store 12)
    (ds tail : Word) (h : s input = StackLookup.field ds ++ tail) :
    (readTagAt input saved result is ir sr).Run s (2*ds.length+2)
      (put (put s input tail) result (ds.reverse ++ s result)) := by
  have run := liftRun (three input saved result is ir sr) s
    (readKey_runs ds tail (s saved) (s result))
  rw [on_three,on_three,← h,put_same] at run
  have e (x : Word) : put (put s input x) saved (s saved) = put s input x := by
    rw [← put_other s (Ne.symm is) x,put_same]
  simpa only [e,put_same] using run

def takeSign (dst : Bank 12) : Block 12 :=
  Block.atom fun v j =>
    if j = 0 then .pop else if j = dst then .push ((v 0).getD false) else .keep

theorem takeSign_runs (dst : Bank 12) (hn : dst ≠ 0) (s : Store 12) (bit : Bool)
    (tail : Word) (h : s 0 = bit::tail) :
    (takeSign dst).Run s 2 (put (put s 0 tail) dst (bit::s dst)) := by
  have run := Block.atom_run (k:=12)
    (fun v j => if j = 0 then .pop else if j = dst then .push ((v 0).getD false) else .keep) s
  have eq : update
      (fun j => if j = 0 then .pop else if j = dst then .push (((s 0).head?).getD false) else .keep) s =
        put (put s 0 tail) dst (bit::s dst) := by
    funext j
    by_cases hj : j = 0
    · subst j; simp [update,put,Ne.symm hn,h,StackOp.apply]
    · by_cases hd : j = dst
      · subst j; simp [update,put,hn,h,StackOp.apply]
      · simp [update,put,hj,hd,StackOp.apply]
  exact eq ▸ run

/-- The two opposite signs and the two strict comparisons are different
pieces of the test. On canonical binary encodings both comparisons
being false is exactly equality of original IDs. -/
def conflict (signA signB ab ba : Bool) : Bool := (signA != signB) && !ab && !ba

theorem conflict_exact {n : Nat} (a b : Literal n) :
    conflict a.sign b.sign (decide (a.index.val < b.index.val))
      (decide (b.index.val < a.index.val)) = (b == CNFTrace.opposite a) := by
  apply Bool.eq_iff_iff.mpr
  rw [beq_iff_eq]
  simp [conflict]
  constructor
  · rintro ⟨⟨hs,h₁⟩,h₂⟩
    have he : a.index = b.index := Fin.ext (by omega)
    cases a with
    | mk i sa =>
      cases b with
      | mk j sb =>
        dsimp at he hs
        subst j
        cases sa <;> cases sb <;> simp_all [CNFTrace.opposite]
  · intro h
    subst b
    cases a with
    | mk ix bit => cases bit <;> simp [CNFTrace.opposite]

#print axioms readTagAt_runs
#print axioms takeSign_runs
#print axioms conflict_exact

end WidthPaper.ReductionComplete.Normalize

