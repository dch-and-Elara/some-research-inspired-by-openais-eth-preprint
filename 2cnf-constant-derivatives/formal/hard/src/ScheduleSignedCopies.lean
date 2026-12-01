import ScheduleSignedDimensions
import ScheduledSigned

set_option autoImplicit false

namespace WidthPaper.ReductionComplete.Normalize

open FinalHard.Blocks StackWire ReadTwo SignedLift

def signedCopiesAfter {d : Nat} (degree : Bank d) (g : Nat) : Block (d+14) :=
  (pullBank degree (0 : Bank 12) 9).seq
    (liftBlock (nextBanks d 12) ((pushMarks 3 (fixedStride g)).seq unaryProduct))

/-- Compute the shared signed group size at the fixed stride from the
physical maximum-degree register, ready for the header and ring writers. -/
theorem signedCopiesAfter_runs {d : Nat} (s : Store d) (degree : Bank d) (g Δ : Nat)
    (read : s degree = marks Δ) :
    let stride := fixedStride g
    ∃ t ≤ (6*stride+11)*Δ+2*stride+4,
      (signedCopiesAfter degree g).Run (twoStores s (fun _ : Bank 12 => [])) t
        (twoStores s (productStore 0 stride (stride*Δ))) := by
  dsimp only
  let stride := fixedStride g
  let blank : Store 12 := fun _ => []
  let seeded := productStore Δ 0 0
  have A := pullBank_runs degree (0 : Bank 12) 9 (by decide) s blank rfl
  have fmt : put blank 0 (marks Δ) = seeded := by
    funext j
    fin_cases j <;> rfl
  simp only [read,show blank 0 = [] from rfl,List.append_nil,marks_len,fmt] at A
  have B := pushMarks_run (3 : Bank 12) stride seeded
  have lay : put seeded 3 (marks stride) = productStore Δ stride 0 := by
    funext j
    fin_cases j <;> rfl
  rw [show seeded 3 = [] from rfl,List.append_nil,lay] at B
  have C := unaryProduct_runs Δ stride 0
  rw [Nat.add_zero,Nat.mul_comm Δ stride] at C
  have run := Block.seq_run A (lift_next_run s (Block.seq_run B C))
  have cost : (6*stride+11)*Δ = (6*stride+5)*Δ+6*Δ := by rw [← Nat.add_mul]
  refine ⟨_,?_,run⟩
  change _ ≤ (6*stride+11)*Δ+2*stride+4
  rw [cost]
  omega

#print axioms signedCopiesAfter_runs

end WidthPaper.ReductionComplete.Normalize
