import SignedDeadlineExact

set_option autoImplicit false

namespace WidthPaper.ReductionComplete.Normalize

open FinalHard.Blocks StackWire ReadTwo SignedLift

private def readDeadlineTable {d : Nat} (table : Bank d) : Block (d+28) :=
  pullBackward table (deadlineMain 0) (deadlineMain 11) (deadlineMain 9)

private def readDeadlineBounds {d : Nat} (lo hi : Bank d) : Block (d+28) :=
  pullPlan (deadlineMain 9) [⟨lo,deadlineMain 5,by decide⟩,⟨hi,deadlineMain 10,by decide⟩]

private def loadDeadline {d : Nat} (table lo hi : Bank d) : Block (d+28) :=
  (readDeadlineTable table).seq (readDeadlineBounds lo hi)

def deadlineAfter {d : Nat} (table lo hi out : Bank d) : Block (d+28) :=
  ((loadDeadline table lo hi).seq (liftBlock (nextBanks d 26) deadlineSearch)).seq
    (extractScratch (d:=d) (k:=26) (deadlineMain 13) (deadlineMain 9) out)

private theorem loadDeadline_runs {d : Nat} (s : Store d) (table lo hi : Bank d)
    (w : Word) (l h : Nat) (wire : s table = w.reverse)
    (a : s lo = marks l) (b : s hi = marks h) :
    (loadDeadline table lo hi).Run (twoStores s (emptyStore 26))
      (9*w.length+3+(6*(l+h)+5)) (twoStores s (deadlineFrame w l h 0 false)) := by
  let p := deadlineFrame w 0 0 0 false
  let L : List (BankPull d 26 (deadlineMain 9)) :=
    [⟨lo,deadlineMain 5,by decide⟩,⟨hi,deadlineMain 10,by decide⟩]
  have A := pullBackward_runs table (deadlineMain 0) (deadlineMain 11) (deadlineMain 9)
    (by decide) (by decide) s (emptyStore 26) rfl rfl
  have fp : put (emptyStore 26) (deadlineMain 0) w = p := by
    rw [show emptyStore 26 = twoStores (emptyStore 12) (emptyStore 12) from (@twoStores_empty 12 12).symm,
      twoStores_put_first]
    apply congrArg (fun q => twoStores q (emptyStore 12))
    funext i; fin_cases i <;> rfl
  rw [wire,List.length_reverse,List.reverse_reverse,show emptyStore 26 (deadlineMain 0) = [] from rfl,
    List.append_nil,fp] at A
  have R := pullPlan_runs (deadlineMain 9) L s p rfl
  have fc : pulledStore L s p = deadlineFrame w l h 0 false := by
    change put (put p (deadlineMain 5) (s lo++p (deadlineMain 5))) (deadlineMain 10)
      (s hi++put p (deadlineMain 5) (s lo++p (deadlineMain 5)) (deadlineMain 10)) = _
    rw [a,b,show p (deadlineMain 5) = [] from rfl,List.append_nil,
      show put p (deadlineMain 5) (marks l) (deadlineMain 10) = [] from rfl,List.append_nil]
    simp only [p,deadlineFrame,twoStores_put_first]
    apply congrArg (fun q => twoStores q (emptyStore 12))
    funext i; fin_cases i <;> rfl
  have time : pullPlanTime L s = 6*(l+h)+5 := by
    change (6*(s lo).length+2+(6*(s hi).length+2+0))+1 = _
    rw [a,b,marks_len,marks_len]
    omega
  rw [fc,time] at R
  exact Block.seq_run A R

def deadlineAfterBudget (L K lo hi U : Nat) : Nat :=
  91*(9*L+3+(6*(lo+hi)+5)+((deadlineStepBudget U+1)*K+1))+31

/-- Ready-to-compose physical search: consume a copy of the actual reverse
matching output and actual live interval counters. The proof does not supply
edge data to the machine. -/
theorem deadlineAfter_runs {d : Nat} (s : Store d) (table lo hi out : Bank d)
    (E : List EdgeIds) (a b U : Nat) (raw : s table = (positiveRowsWire E).reverse)
    (rlo : s lo = marks a) (rhi : s hi = marks b)
    (fit : ∀ e ∈ E, e.1 ≤ U ∧ e.2 ≤ U) (lc : a ≤ U) (hc : b ≤ U) :
    ∃ t ≤ deadlineAfterBudget (positiveRowsWire E).length E.length a b U,
      (deadlineAfter table lo hi out).Run (twoStores s (emptyStore 26)) t
        (twoStores (put s out (marks (firstRoute a b E)++s out)) (emptyStore 26)) := by
  let w := positiveRowsWire E
  let k := firstRoute a b E
  let f := deadlineFrame (positiveRowsWire (E.drop (k+1))) a b k (decide (k<E.length))
  have A := loadDeadline_runs s table lo hi w a b raw rlo rhi
  obtain ⟨u,hu,R⟩ := deadlineSearch_runs E a b 0 U fit lc hc
  rw [Nat.zero_add] at R
  have AB := Block.seq_run A (lift_next_run s R)
  let K := 9*w.length+3+(6*(a+b)+5)+((deadlineStepBudget U+1)*E.length+1)
  have bound : 9*w.length+3+(6*(a+b)+5)+u ≤ K := by dsimp only [K]; omega
  have bs : boundedStore f K := fun j => (right_growth AB j).trans bound
  obtain ⟨v,hv,C⟩ := extractScratch_runs (deadlineMain 13) (deadlineMain 9) out
    (by decide) s f rfl K bs
  have read : f (deadlineMain 13) = marks k := (twoStores_left ..).trans rfl
  rw [read] at C
  exact ⟨9*w.length+3+(6*(a+b)+5)+u+v,by change _ ≤ 91*K+31; omega,Block.seq_run AB C⟩

/-- The exact finite manuscript deadline from the actual matching rows,
including cases where the remaining copy interval contains no port. -/
theorem deadlineAfter_exact {d N L S Δ : Nat} (s : Store d) (table lo hi out : Bank d)
    (E : List (Fin N × Fin N)) (hS : 2 ≤ S) (fits : ∀ v, degree E v ≤ Δ) (size : L+1 = block S Δ)
    (v : Fin N) (j : Fin (L+1)) (U : Nat)
    (raw : s table = (numericCNFWire (matchingRows (E.map bareEdgeIds) (L+1) S)).reverse)
    (rlo : s lo = marks (v.val*(L+1)+j.val)) (rhi : s hi = marks ((v.val+1)*(L+1)))
    (fit : N*(L+1) ≤ U) :
    let w := s table
    ∃ t ≤ deadlineAfterBudget w.length E.length (v.val*(L+1)+j.val) ((v.val+1)*(L+1)) U,
      (deadlineAfter table lo hi out).Run (twoStores s (emptyStore 26)) t
        (twoStores (put s out (marks (deadline hS fits size v j)++s out)) (emptyStore 26)) := by
  let P := matchingPairs (E.map bareEdgeIds) (L+1) S
  have h : s table = (positiveRowsWire P).reverse := by
    rw [raw,matchingRows_as_positive]
    rfl
  have b (x : EdgeIds) (m : x ∈ P) : x.1 ≤ U ∧ x.2 ≤ U := by
    obtain ⟨i,eq⟩ := List.mem_ofFn.mp m
    let k : Fin E.length := Fin.cast (List.length_map _) i
    rw [show x = matchingPair (E.map bareEdgeIds) i (L+1) S from eq.symm]
    have C := matchingPair_exact E hS fits size k
    have same : (⟨k.val,by simpa only [List.length_map] using k.isLt⟩ : Fin (E.map bareEdgeIds).length) = i :=
      Fin.ext rfl
    dsimp only at C
    rw [same] at C
    rw [C]
    exact ⟨(numbering N L (route E hS fits size k false)).isLt.le.trans fit,
      (numbering N L (route E hS fits size k true)).isLt.le.trans fit⟩
  have high : (v.val+1)*(L+1) ≤ U := (Nat.mul_le_mul_right (L+1) v.isLt).trans fit
  have low : v.val*(L+1)+j.val ≤ U := by
    have k := j.isLt
    have hw : v.val*(L+1)+j.val ≤ (v.val+1)*(L+1) := by rw [Nat.succ_mul]; omega
    exact hw.trans high
  obtain ⟨t,ht,R⟩ := deadlineAfter_runs s table lo hi out P
    (v.val*(L+1)+j.val) ((v.val+1)*(L+1)) U h rlo rhi b low high
  have len : P.length = E.length := by simp [P,matchingPairs]
  rw [show firstRoute (v.val*(L+1)+j.val) ((v.val+1)*(L+1)) P =
    deadline hS fits size v j from firstRoute_eq_deadline E hS fits size v j] at R
  rw [len] at ht
  dsimp only
  rw [h,List.length_reverse]
  exact ⟨t,ht,R⟩

#print axioms deadlineAfter_runs
#print axioms deadlineAfter_exact

end WidthPaper.ReductionComplete.Normalize

