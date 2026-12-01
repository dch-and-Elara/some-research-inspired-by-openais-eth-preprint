import ScheduleTruthRows
import AddressSlotOrder

set_option autoImplicit false

namespace WidthPaper.ReductionComplete.Normalize

open ReadTwo FinalHard.Blocks StackWire

def hitStore (wire : Word) (needle : Nat) (seen : Bool) : Store 12 :=
  fun j => if j = 0 then wire else if j = 4 then marks needle
    else if j = 8 then (if seen then [true] else []) else []

private def recordHit (flags : Word) : Block 12 :=
  if flags == [false,false] then assignTrue else Block.skip
where
  assignTrue : Block 12 := (changeOne 8 .pop).seq (changeOne 8 (.push true))

def scanHitLiteral : Block 12 := (loadLiteralAt 2 3).seq
  ((compareUnaryAt 3 4 (by decide) (by decide) (by decide)).seq
    ((compareUnaryAt 4 3 (by decide) (by decide) (by decide)).seq
      ((branchFlags 12 2 recordHit).seq ((clear 3).seq (changeOne 2 .pop)))))

theorem scanHitLiteral_runs (l : Nat × Bool) (tail : Word) (i : Nat) (seen : Bool) :
    ∃ t ≤ 8*l.1+4*min l.1 i+50,
      scanHitLiteral.Run (hitStore (numericLiteralWire l++tail) i seen) t
        (hitStore tail i (seen || (l.1 == i))) := by
  let n := l.1
  let s := hitStore (numericLiteralWire l++tail) i seen
  let a := put (put (put s 0 tail) 2 [l.2]) 3 (marks n)
  let f : Word := [decide (i < n),decide (n < i)]
  let z := put a 12 f
  let found := seen || (n == i)
  let d := put a 8 (if found then [true] else [])
  let e := put d 3 []
  have A := loadLiteralAt_runs (2 : Bank 12) 3 (by decide) (by decide) (by decide) (by decide)
    (by decide) s l.2 (marks n) tail rfl rfl
  have A' : (loadLiteralAt 2 3).Run s (5*n+5) a := by
    simpa only [show s 2 = [] from rfl,show s 3 = [] from rfl,List.append_nil,marks_len] using A
  obtain ⟨u,hu,B⟩ := compareUnaryAt_runs 3 4 (by decide) (by decide) (by decide) a n i
    rfl rfl rfl rfl
  let b := put a 12 [decide (n < i)]
  obtain ⟨v,hv,C⟩ := compareUnaryAt_runs 4 3 (by decide) (by decide) (by decide) b i n
    rfl rfl rfl rfl
  have C' : (compareUnaryAt 4 3 (by decide) (by decide) (by decide)).Run b v z := by
    simpa only [b,put_here,put_again,f,z] using C
  have tests : (f == [false,false]) = (n == i) := by
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq,f,List.cons.injEq,decide_eq_false_iff_not,and_true]
    omega
  have middle : ∃ j ≤ 4, (recordHit f).Run a j d := by
    by_cases same : n = i
    · have T : (f == [false,false]) = true := by rw [tests]; simp [same]
      have P := changeOne_run (8 : Bank 12) .pop a
      have a₀ : a 8 = if seen then [true] else [] := rfl
      have A₀ : (changeOne 8 .pop).Run a 2 (put a 8 []) := by
        cases seen <;> simp [a₀,StackOp.apply] at P <;> exact P
      have Q := changeOne_run (8 : Bank 12) (.push true) (put a 8 [])
      have out : put (put a 8 []) 8 (StackOp.apply (.push true) (put a 8 [] 8)) = d := by
        simp only [put_here,StackOp.apply,put_again,d,found,same,beq_self_eq_true,Bool.or_true,if_true]
      rw [out] at Q
      exact ⟨4,le_rfl,by simpa only [recordHit,T,if_true,recordHit.assignTrue] using Block.seq_run A₀ Q⟩
    · have T : (f == [false,false]) = false := by rw [tests]; simp [same]
      have out : d = a := by
        change put a 8 (if found then [true] else []) = a
        rw [show found = seen by simp [found,same],← show a 8 = (if seen then [true] else []) from rfl]
        exact put_same ..
      rw [out]
      exact ⟨1,by decide,by simpa only [recordHit,T,if_false] using Block.skip_run a⟩
  obtain ⟨w,hw,D⟩ := middle
  have aRestore : put z 12 [] = a := by
    change put (put a 12 _) 12 [] = a
    rw [put_again,← show a 12 = [] from rfl,put_same]
  have E := branchFlags_runs 12 f [] z d (by simp only [z,put_here,List.append_nil]) recordHit w
    (by simpa only [aRestore] using D)
  have F := clear_run (3 : Bank 12) d
  rw [show d 3 = marks n from rfl,marks_len] at F
  have G := changeOne_run (2 : Bank 12) .pop e
  have out : put e 2 (StackOp.apply .pop (e 2)) = hitStore tail i found := by
    funext j
    fin_cases j <;> rfl
  rw [out] at G
  have all := Block.seq_run A' (Block.seq_run B (Block.seq_run C'
    (Block.seq_run E (Block.seq_run F G))))
  have hf : f.length = 2 := rfl
  refine ⟨_,?_,all⟩
  rw [hf]
  rw [Nat.min_comm i n] at hv
  change _ ≤ 8*n+4*min n i+50
  omega

#print axioms scanHitLiteral_runs

end WidthPaper.ReductionComplete.Normalize

