import SchedulePullBank
import ScheduleSignedBudget

set_option autoImplicit false

namespace WidthPaper.ReductionComplete.Normalize

open FinalHard.Blocks StackWire ReadTwo

def signedDimensionsAfter {d : Nat} (vertices copies budget : Bank d) (zero : Bool) :
    Block (d+14+14) :=
  let l := firstBanks d 12
  let r := nextBanks (d+14) 12
  let count := (pullBank vertices (0 : Bank 12) 9).seq
    ((pullBank copies (3 : Bank 12) 9).seq (liftBlock (nextBanks d 12) unaryProduct))
  let fuel := l (if zero then budget else vertices)
  let k := if zero then Block.skip else pullBank (l budget) (8 : Bank 12) 9
  (liftBlock (firstBanks (d+14) 12) count).seq
    ((pullBank fuel (0 : Bank 12) 9).seq
      ((pullBank (l copies) (3 : Bank 12) 9).seq (k.seq (liftBlock r (signedBudgetBlock zero)))))

/-- Produce both signed header fields on the same execution. The copy
count must already be the physical value used by the signed layout. -/
theorem signedDimensionsAfter_runs {d : Nat} (s : Store d) (vertices copies budget : Bank d)
    (N B K M : Nat) (zero : Bool) (n : s vertices = marks N) (b : s copies = marks B)
    (k : s budget = marks K) (bounds : N ≤ M ∧ B ≤ M ∧ K ≤ M) :
    ∃ t ≤ 2*(6*M+5)*(M+M)+30*M+15,
      (signedDimensionsAfter vertices copies budget zero).Run
        (@twoStores (d+14) 12 (@twoStores d 12 s (fun _ : Bank 12 => [])) (fun _ : Bank 12 => [])) t
        (@twoStores (d+14) 12 (@twoStores d 12 s (productStore 0 B (N*B)))
          (productStore 0 (if zero then B else B-1) (if zero then B*K else N*B-N+K))) := by
  let empty : Store 12 := fun _ => []
  let v := put empty 0 (marks N)
  have A := pullBank_runs vertices (0 : Bank 12) 9 (by decide) s empty rfl
  have F := pullBank_runs copies (3 : Bank 12) 9 (by decide) s v rfl
  simp only [n,b,show empty 0 = [] from rfl,show v 3 = [] from rfl,List.append_nil,marks_len] at A F
  have fmt : put v 3 (marks B) = productStore N B 0 := by
    funext j
    fin_cases j <;> rfl
  rw [fmt] at F
  have Q := unaryProduct_runs N B 0
  rw [Nat.add_zero] at Q
  have first := lift_first_run empty (Block.seq_run A (Block.seq_run F (lift_next_run s Q)))
  let l := firstBanks d 12
  let old := twoStores s (productStore 0 B (N*B))
  let init := if zero then K else N
  let q := put empty 0 (marks init)
  let p := put q 3 (marks B)
  have h₀ : old (l (if zero then budget else vertices)) = marks init := by
    dsimp only [old,l]
    rw [twoStores_left]
    cases zero <;> assumption
  have h₁ : old (l copies) = marks B := (twoStores_left _ _ _).trans b
  have X := pullBank_runs (l (if zero then budget else vertices)) (0 : Bank 12) 9 (by decide) old empty rfl
  have Y := pullBank_runs (l copies) (3 : Bank 12) 9 (by decide) old q rfl
  simp only [h₀,h₁,show empty 0 = [] from rfl,show q 3 = [] from rfl,List.append_nil,marks_len] at X Y
  have last : ∃ u ≤ 6*M+3,
      (if zero then Block.skip else pullBank (l budget) (8 : Bank 12) 9).Run
        (@twoStores (d+14) 12 old p) u (@twoStores (d+14) 12 old (productStore init B (if zero then 0 else K))) := by
    cases zero
    · have R := pullBank_runs (l budget) (8 : Bank 12) 9 (by decide) old p rfl
      have h : old (l budget) = marks K := (twoStores_left _ _ _).trans k
      have finish : put p 8 (marks K) = productStore init B K := by
        funext j
        fin_cases j <;> rfl
      simp only [h,show p 8 = [] from rfl,List.append_nil,marks_len,finish] at R
      exact ⟨6*K+2,by have hh := bounds.2.2; omega,R⟩
    · have eq : p = productStore init B 0 := by
        funext j
        fin_cases j <;> rfl
      exact ⟨1,by omega,eq ▸ Block.skip_run (@twoStores (d+14) 12 old p)⟩
  obtain ⟨u,hu,U⟩ := last
  obtain ⟨t,ht,Z⟩ := signedBudgetBlock_runs zero N B K
  have run := Block.seq_run first (Block.seq_run X (Block.seq_run Y (Block.seq_run U (lift_next_run old Z))))
  have initM : init ≤ M := by cases zero <;> first | exact bounds.1 | exact bounds.2.2
  have sum : N+K ≤ M+M := Nat.add_le_add bounds.1 bounds.2.2
  have mul : 6*B+5 ≤ 6*M+5 := by have hh := bounds.2.1; omega
  have fuelCost := Nat.mul_le_mul mul sum
  have totalCost := Nat.mul_le_mul mul (show N ≤ M+M by have hh := bounds.1; omega)
  obtain ⟨nM,bM,kM⟩ := bounds
  refine ⟨_,?_,run⟩
  have twice : 2*(6*M+5)*(M+M) =
      (6*M+5)*(M+M)+(6*M+5)*(M+M) := by rw [Nat.mul_assoc,Nat.two_mul]
  rw [twice]
  omega

#print axioms signedDimensionsAfter_runs

end WidthPaper.ReductionComplete.Normalize
