import SignedMachineScope

set_option autoImplicit false

namespace WidthPaper.ReductionComplete.Normalize

open FinalHard.Blocks StackWire ReadTwo

private def compareLoad {d : Nat} (a b : Bank d) : Block (d+14) :=
  pullPlan (9 : Bank 12) [⟨a,3,by decide⟩,⟨b,4,by decide⟩]

private def lessStage {d : Nat} (a b : Bank d) : Block (d+14) :=
  (compareLoad a b).seq (liftBlock (nextBanks d 12)
    (compareUnaryAt 3 4 (by decide) (by decide) (by decide)))

def lessAfter {d : Nat} (a b out : Bank d) : Block (d+14) :=
  (lessStage a b).seq (extractScratch (d:=d) (k:=12) 12 9 out)

def lessBudget (a b : Nat) : Nat := 49*(8*(a+b)+18)+17

/-- Physically compare two retained unary ordinals, append the flag,
and restore the whole temporary comparison workspace. -/
theorem lessAfter_runs {d : Nat} (s : Store d) (a b out : Bank d) (m n : Nat)
    (h : s a = marks m) (k : s b = marks n) :
    ∃ t ≤ lessBudget m n,
      (lessAfter a b out).Run (twoStores s (emptyStore 12)) t
        (twoStores (put s out (decide (m<n)::s out)) (emptyStore 12)) := by
  let q := equalityStore m n []
  have A := pullPlan_runs (9 : Bank 12) [⟨a,3,by decide⟩,⟨b,4,by decide⟩] s (emptyStore 12) rfl
  change (compareLoad a b).Run _ (6*(s a).length+2+(6*(s b).length+2)+1)
    (twoStores s (put (put (emptyStore 12) 3 (s a++[])) 4 (s b++[]))) at A
  rw [h,k,marks_len,marks_len,List.append_nil,List.append_nil] at A
  have fmt : put (put (emptyStore 12) 3 (marks m)) 4 (marks n) = q := by
    change _ = put _ 12 []
    exact (put_same ..).symm
  rw [fmt] at A
  obtain ⟨u,hu,B⟩ := compareUnaryAt_runs 3 4 (by decide) (by decide) (by decide) q m n rfl rfl rfl rfl
  let z := put q 12 [decide (m<n)]
  rw [show q 12 = [] from rfl] at B
  have AB := Block.seq_run A (lift_next_run s B)
  let K := 8*(m+n)+18
  have cap : 6*m+2+(6*n+2)+1+u ≤ K := by
    have q := Nat.min_le_left m n
    dsimp only [K]
    omega
  have bounded : boundedStore z K := fun j => (right_growth AB j).trans cap
  obtain ⟨v,hv,C⟩ := extractScratch_runs 12 9 out (by decide) s z rfl K bounded
  rw [show z 12 = [decide (m<n)] from put_here ..,List.singleton_append] at C
  exact ⟨6*m+2+(6*n+2)+1+u+v,by change _ ≤ 49*K+17; omega,Block.seq_run AB C⟩

theorem lessBudget_mono (a b U : Nat) (h : a ≤ U) (k : b ≤ U) :
    lessBudget a b ≤ lessBudget U U := by unfold lessBudget; omega

#print axioms lessAfter_runs

end WidthPaper.ReductionComplete.Normalize

