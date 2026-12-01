import SignedLiveDegree
import SignedPhysicalHeaders

set_option autoImplicit false

namespace WidthPaper.ReductionComplete.Normalize

open FinalHard.Blocks StackWire ReadTwo SignedLift Emitter CNFTrace

abbrev headerRingWork (d : Nat) := d+14+14+14+18

def headerRingOld (d : Nat) (j : Bank d) : Bank (d+14+14+14) :=
  firstBanks (d+14+14) 12 (firstBanks (d+14) 12 (firstBanks d 12 j))

def preludeOriginal (d : Nat) (j : Bank d) : Bank (headerRingWork d) :=
  firstBanks (d+14+14+14) 16 (headerRingOld d j)

def headerRingCopies (d : Nat) : Bank (d+14+14+14) :=
  firstBanks (d+14+14) 12 (firstBanks (d+14) 12 (copyCountBank d))

def signedPreludeAfter {d : Nat} (vertices degree budget : Bank d) (g : Nat) (z : Bool) :
    Block (headerRingWork d) :=
  let k := d+14+14+14
  let P : Block k := signedSizesAfter vertices degree budget g z
  let Q : Block (headerRingWork d) :=
    @liftBlock k (headerRingWork d) (firstBanks k 16) P
  Q.seq (ringSeriesAfter (headerRingOld d vertices) (headerRingCopies d))

def headerRingCost (g M : Nat) : Nat :=
  signedSizesCost g M+ringSeriesCost ((fixedStride g+1)*M)

theorem headerRingCost_poly (g : Nat) {f : Nat → Nat} (p : StepPolynomial f) :
    StepPolynomial (fun n => headerRingCost g (f n)) :=
  (signedSizesCost_poly g p).add (ringSeriesCost_poly ((StepPolynomial.constant (fixedStride g+1)).mul p))

/-- The charged continuation computes the stride, both size fields and
every implication clause using the actual maximum and header registers.
No clause or output count is supplied by the proof. -/
theorem signedPreludeAfter_runs {d : Nat} (s : Store d) (vertices degree budget : Bank d)
    (N Δ K g M : Nat) (z : Bool) (readN : s vertices = marks N) (readΔ : s degree = marks Δ)
    (readK : s budget = marks K) (fit : N ≤ M ∧ Δ ≤ M ∧ K ≤ M) :
    let B := fixedStride g*Δ
    let k := d+14+14+14
    let a : Store 12 := fun _ => []
    let b : Store 16 := fun _ => []
    ∃ t ≤ headerRingCost g M, ∃ q : Store (headerRingWork d),
      (signedPreludeAfter vertices degree budget g z).Run
        (@twoStores k 16 (@twoStores (d+14+14) 12 (@twoStores (d+14) 12 (@twoStores d 12 s a) a) a) b) t q ∧
      q (firstBanks k 16 (headerRingCopies d)) = marks B ∧
      q (firstBanks k 16 (signedVertexBank d)) = marks (N*B) ∧
      q (firstBanks k 16 (signedBudgetBank d)) = marks (if z then B*K else N*B-N+K) ∧
      q (ringSeriesBank k) = (numericCNFWire (allRingRows B N 0)).reverse ∧
      ∀ j : Bank d, q (preludeOriginal d j) = s j := by
  dsimp only
  let s₁ := fixedStride g
  let B := s₁*Δ
  let a : Store 12 := fun _ => []
  let b : Store 16 := fun _ => []
  let k := d+14+14+14
  let q₁ : Store (d+14) := twoStores s (productStore 0 s₁ B)
  let q₂ : Store (d+14+14) := @twoStores (d+14) 12 q₁ (productStore 0 B (N*B))
  let q₃ : Store k := @twoStores (d+14+14) 12 q₂ (productStore 0 (if z then B else B-1) (if z then B*K else N*B-N+K))
  obtain ⟨u,hu,A⟩ := signedSizesAfter_runs s vertices degree budget N Δ K g M z readN readΔ readK fit
  have hn : q₃ (headerRingOld d vertices) = marks N :=
    (twoStores_left ..).trans ((twoStores_left ..).trans ((twoStores_left ..).trans readN))
  have hb : q₃ (headerRingCopies d) = marks B :=
    (twoStores_left ..).trans ((twoStores_left ..).trans ((twoStores_right ..).trans rfl))
  have hM : M ≤ (s₁+1)*M := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  have hB : B ≤ (s₁+1)*M := Nat.mul_le_mul (Nat.le_succ _) fit.2.1
  obtain ⟨v,hv,C⟩ := ringSeriesAfter_runs q₃ (headerRingOld d vertices) (headerRingCopies d)
    N B ((s₁+1)*M) hn hb ⟨fit.1.trans hM,hB⟩
  refine ⟨u+v,Nat.add_le_add hu hv,_,Block.seq_run (lift_first_run b A) C,?_,?_,?_,?_,?_⟩
  · exact (twoStores_left ..).trans hb
  · exact (twoStores_left ..).trans ((twoStores_left ..).trans ((twoStores_right ..).trans rfl))
  · exact (twoStores_left ..).trans ((twoStores_right ..).trans rfl)
  · exact (twoStores_right ..).trans rfl
  · intro j
    exact (twoStores_left ..).trans ((twoStores_left ..).trans ((twoStores_left ..).trans (twoStores_left ..)))

#print axioms signedPreludeAfter_runs

end WidthPaper.ReductionComplete.Normalize
