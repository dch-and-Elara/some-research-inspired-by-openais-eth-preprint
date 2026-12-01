import SignedMachineScope
import ScheduleSignedRankWire
import ScheduleSignedBudget
import ScheduleEdgeTest

set_option autoImplicit false

namespace WidthPaper.ReductionComplete.Normalize

open FinalHard.Blocks StackWire ReadTwo

private def rankLoad {d : Nat} (edges vertex cursorIndex : Bank d) : Block (d+18) :=
  pullPlan (9 : Bank 16) [⟨edges,0,by decide⟩,⟨vertex,4,by decide⟩,⟨cursorIndex,16,by decide⟩]

def portRankAfter {d : Nat} (edges vertex cursorIndex out : Bank d) : Block (d+18) :=
  ((rankLoad edges vertex cursorIndex).seq (liftBlock (nextBanks d 16) countDegreePrefix)).seq
    (extractScratch (d:=d) (k:=16) 14 9 out)

private theorem rankLoad_runs {d : Nat} (s : Store d) (edges vertex cursorIndex : Bank d)
    (w : Word) (v n : Nat) (e : s edges = w) (r : s vertex = marks v) (c : s cursorIndex = marks n) :
    (rankLoad edges vertex cursorIndex).Run (twoStores s (emptyStore 16))
      (6*(w.length+v+n)+7) (twoStores s (prefixDegreeStore w v 0 n)) := by
  have A := pullPlan_runs (9 : Bank 16)
    [⟨edges,0,by decide⟩,⟨vertex,4,by decide⟩,⟨cursorIndex,16,by decide⟩] s (emptyStore 16) rfl
  change (rankLoad edges vertex cursorIndex).Run _
    ((6*(s edges).length+2+(6*(s vertex).length+2+(6*(s cursorIndex).length+2)))+1)
    (twoStores s (put (put (put (emptyStore 16) 0 (s edges++[])) 4 (s vertex++[])) 16 (s cursorIndex++[]))) at A
  rw [e,r,c,marks_len,marks_len,List.append_nil,List.append_nil,List.append_nil] at A
  have eq : put (put (put (emptyStore 16) 0 w) 4 (marks v)) 16 (marks n) =
      prefixDegreeStore w v 0 n := by
    funext j; fin_cases j <;> rfl
  rwa [eq,show 6*w.length+2+(6*v+2+(6*n+2))+1 = 6*(w.length+v+n)+7 by omega] at A

def rankAfterBudget (L v n M : Nat) : Nat :=
  61*(6*(L+v+n)+8+(36*M+170)*n)+21

open private WidthPaper.ReductionComplete.Normalize.signedOldRows from ScheduleSignedPrefix

private theorem positive_exact (E : List EdgeIds) :
    positiveRows E = WidthPaper.ReductionComplete.Normalize.signedOldRows E := by
  apply List.map_congr_left
  intro e _
  rcases e with ⟨a,b⟩
  rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1900000 in
/-- Prefix rank from the physically retained host-ordered wire. Both the prefix
index and the endpoint are consumed by a copied, counted linear scan. -/
theorem portRankAfter_runs {d : Nat} (s : Store d) (edges vertex cursorIndex out : Bank d)
    (E : List EdgeIds) (j : Fin E.length) (side : Bool) (M : Nat)
    (loopless : ∀ e ∈ E, e.1 ≠ e.2) (fits : ∀ e ∈ E, e.1 ≤ M ∧ e.2 ≤ M)
    (ord : s edges = positiveRowsWire E)
    (num : s vertex = marks (if side then E[j].2 else E[j].1)) (idx : s cursorIndex = marks j.val) :
    let v := if side then E[j].2 else E[j].1
    ∃ t ≤ rankAfterBudget (positiveRowsWire E).length v j.val M,
      (portRankAfter edges vertex cursorIndex out).Run (twoStores s (emptyStore 16)) t
        (twoStores (put s out (marks (SignedLift.rankAt E j side)++s out)) (emptyStore 16)) := by
  dsimp only
  let v := if side then E[j].2 else E[j].1
  let w := positiveRowsWire E
  let rows := WidthPaper.ReductionComplete.Normalize.signedOldRows E
  let result := prefixDegreeStore (numericCNFWire (rows.drop j.val)) v (SignedLift.rankAt E j side) 0
  obtain ⟨b,hb,B⟩ := signedPortRank_runs E j side M loopless fits
  have input : numericCNFWire rows = w := congrArg numericCNFWire (positive_exact E).symm
  change countDegreePrefix.Run (prefixDegreeStore (numericCNFWire rows) v 0 j.val) b result at B
  rw [input] at B
  have A := rankLoad_runs s edges vertex cursorIndex w v j.val ord num idx
  have AB := Block.seq_run A (lift_next_run s B)
  let K := 6*(w.length+v+j.val)+8+(36*M+170)*j.val
  have bound : 6*(w.length+v+j.val)+7+b ≤ K := by dsimp only [K]; omega
  have cap : boundedStore result K := fun i => (right_growth AB i).trans bound
  obtain ⟨c,hc,C⟩ := extractScratch_runs 14 9 out (by decide) s result rfl K cap
  change (extractScratch 14 9 out).Run (twoStores s result) c
    (twoStores (put s out (marks (SignedLift.rankAt E j side)++s out)) (emptyStore 16)) at C
  exact ⟨6*(w.length+v+j.val)+7+b+c,by change _ ≤ 61*K+21; omega,Block.seq_run AB C⟩

/-- Compute the product of two marked counters by actual unary copying and
accumulation, then append the product to the destination numeral. -/
def appendProductAfter {d : Nat} (x y out : Bank d) : Block (d+18) :=
  let P := pullPlan (9 : Bank 16) [⟨x,0,by decide⟩,⟨y,3,by decide⟩]
  let R : Block 16 := liftBlock (firstBanks 12 2) unaryProduct
  (P.seq (liftBlock (nextBanks d 16) R)).seq (extractScratch (d:=d) (k:=16) 8 9 out)

def appendProductCost (a b : Nat) : Nat := 61*(6*(a+b)+6+(6*b+5)*a)+21

theorem appendProductAfter_runs {d : Nat} (s : Store d) (x y out : Bank d)
    (a b : Nat) (aRead : s x = marks a) (bRead : s y = marks b) :
    ∃ t ≤ appendProductCost a b,
      (appendProductAfter x y out).Run (twoStores s (emptyStore 16)) t
        (twoStores (put s out (marks (a*b)++s out)) (emptyStore 16)) := by
  let W : Store 16 := twoStores (productStore a b 0) (emptyStore 2)
  let V : Store 16 := twoStores (productStore 0 b (a*b)) (emptyStore 2)
  have A := pullPlan_runs (9 : Bank 16) [⟨x,0,by decide⟩,⟨y,3,by decide⟩] s (emptyStore 16) rfl
  change (pullPlan _ _).Run _ _ (twoStores s (put (put (emptyStore 16) 0 (s x++[])) 3 (s y++[]))) at A
  have w : put (put (emptyStore 16) 0 (marks a)) 3 (marks b) = W := by
    funext j; fin_cases j <;> rfl
  simp only [pullPlanTime,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero,
    aRead,bRead,marks_len,List.append_nil,w] at A
  have B := lift_next_run s (lift_first_run (emptyStore 2) (unaryProduct_runs a b 0))
  rw [Nat.add_zero (a*b)] at B
  have AB := Block.seq_run A B
  let K := 6*(a+b)+6+(6*b+5)*a
  have cb : (6*a+2+(6*b+2))+1+((6*b+5)*a+1) = K := by dsimp only [K]; omega
  change ((pullPlan (9 : Bank 16) [⟨x,0,by decide⟩,⟨y,3,by decide⟩]).seq
      (liftBlock (nextBanks d 16) (liftBlock (firstBanks 12 2) unaryProduct))).Run
    (twoStores s (emptyStore 16)) ((6*a+2+(6*b+2))+1+((6*b+5)*a+1)) (twoStores s V) at AB
  rw [cb] at AB
  have cap : boundedStore V K := right_growth AB
  obtain ⟨c,hc,C⟩ := extractScratch_runs 8 9 out (by decide) s V rfl K cap
  change (extractScratch 8 9 out).Run (twoStores s V) c
    (twoStores (put s out (marks (a*b)++s out)) (emptyStore 16)) at C
  exact ⟨K+c,by change _ ≤ 61*K+21; omega,Block.seq_run AB C⟩

theorem rankAfterBudget_mono (L v n M L' v' n' M' : Nat)
    (a : L ≤ L') (b : v ≤ v') (c : n ≤ n') (d : M ≤ M') :
    rankAfterBudget L v n M ≤ rankAfterBudget L' v' n' M' := by
  unfold rankAfterBudget
  apply Nat.add_le_add_right
  apply Nat.mul_le_mul_left
  have prod := Nat.mul_le_mul (Nat.add_le_add_right (Nat.mul_le_mul_left 36 d) 170) c
  omega

theorem appendProductCost_mono (a b A B : Nat) (ha : a ≤ A) (hb : b ≤ B) :
    appendProductCost a b ≤ appendProductCost A B := by
  unfold appendProductCost
  apply Nat.add_le_add_right
  apply Nat.mul_le_mul_left
  have prod := Nat.mul_le_mul (Nat.add_le_add_right (Nat.mul_le_mul_left 6 hb) 5) ha
  omega

#print axioms portRankAfter_runs
#print axioms appendProductAfter_runs

end WidthPaper.ReductionComplete.Normalize

