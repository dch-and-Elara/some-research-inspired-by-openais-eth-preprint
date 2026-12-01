import ScheduleSignedCopies
import AddressPolyBound
import ScheduleSignedRingsExact

set_option autoImplicit false

namespace WidthPaper.ReductionComplete.Normalize

open FinalHard.Blocks StackWire ReadTwo SignedLift Emitter

def copyCountBank (d : Nat) : Bank (d+14) := nextBanks d 12 8

def signedSizesAfter {d : Nat} (vertices degree budget : Bank d) (g : Nat) (zero : Bool) :
    Block (d+14+14+14) :=
  let a := firstBanks d 12
  let p : Block (d+14) := signedCopiesAfter degree g
  let b : Block (d+14+14) := liftBlock (firstBanks (d+14) 12) p
  (liftBlock (firstBanks (d+14+14) 12) b).seq
    (signedDimensionsAfter (a vertices) (copyCountBank d) (a budget) zero)

def signedVertexBank (d : Nat) : Bank (d+14+14+14) :=
  firstBanks (d+14+14) 12 (nextBanks (d+14) 12 8)

def signedBudgetBank (d : Nat) : Bank (d+14+14+14) :=
  nextBanks (d+14+14) 12 8

def signedSizesCost (g M : Nat) : Nat :=
  let S := fixedStride g
  let U := (S+1)*M
  (6*S+11)*M+2*S+4+(2*(6*U+5)*(U+U)+30*U+15)

theorem signedSizesCost_poly (g : Nat) {f : Nat → Nat} (p : StepPolynomial f) :
    StepPolynomial (fun n => signedSizesCost g (f n)) := by
  let c := StepPolynomial.constant
  let S := fixedStride g
  let U := (c (S+1)).mul p
  exact ((((c (6*S+11)).mul p).add (c (2*S))).add (c 4)).add
    (((((c 2).mul ((((c 6).mul U).add (c 5)))).mul (U.add U)).add ((c 30).mul U)).add (c 15))

/-- Read the degree actually stored by the scan, and run the original two
budget formulas on the same registers. Copies, vertex count, and budget
are all physically materialized here. -/
theorem signedSizesAfter_runs {d : Nat} (s : Store d) (vertices degree budget : Bank d)
    (N Δ K g M : Nat) (zero : Bool) (readN : s vertices = marks N) (readD : s degree = marks Δ)
    (readK : s budget = marks K) (bounds : N ≤ M ∧ Δ ≤ M ∧ K ≤ M) :
    let S := fixedStride g
    let B := S*Δ
    ∃ t ≤ signedSizesCost g M,
      (signedSizesAfter vertices degree budget g zero).Run
        (@twoStores (d+14+14) 12 (@twoStores (d+14) 12 (@twoStores d 12 s (fun _ : Bank 12 => []))
          (fun _ : Bank 12 => [])) (fun _ : Bank 12 => [])) t
        (@twoStores (d+14+14) 12 (@twoStores (d+14) 12 (@twoStores d 12 s (productStore 0 S B))
          (productStore 0 B (N*B))) (productStore 0 (if zero then B else B-1)
          (if zero then B*K else N*B-N+K))) := by
  dsimp only
  let S := fixedStride g
  let B := S*Δ
  let U := (S+1)*M
  let x := twoStores s (productStore 0 S B)
  let a : Store 12 := fun _ => []
  obtain ⟨u,hu,A⟩ := signedCopiesAfter_runs s degree g Δ readD
  have H := lift_first_run a (lift_first_run a A)
  have hM : M ≤ U := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  have hB : B ≤ U := Nat.mul_le_mul (Nat.le_succ S) bounds.2.1
  obtain ⟨v,hv,C⟩ := signedDimensionsAfter_runs x (firstBanks d 12 vertices)
    (copyCountBank d) (firstBanks d 12 budget) N B K U zero
    ((twoStores_left ..).trans readN) ((twoStores_right ..).trans rfl)
    ((twoStores_left ..).trans readK) ⟨bounds.1.trans hM,hB,bounds.2.2.trans hM⟩
  refine ⟨u+v,?_,Block.seq_run H C⟩
  have step := Nat.mul_le_mul_left (6*S+11) bounds.2.1
  change u ≤ (6*S+11)*Δ+2*S+4 at hu
  change v ≤ 2*(6*U+5)*(U+U)+30*U+15 at hv
  change _ ≤ (6*S+11)*M+2*S+4+(2*(6*U+5)*(U+U)+30*U+15)
  omega

private abbrev rr := nextBanks 12 2
private abbrev rs := firstBanks 12 2

def ringSeriesAfter {d : Nat} (vertices copies : Bank d) : Block (d+18) :=
  (pullBank copies (rr 0) (rs 9)).seq
    ((pullBank vertices (rr 1) (rs 9)).seq (liftBlock (nextBanks d 16) ((changeOne (rs 4) (.push true)).seq allRingsBlock)))

def ringSeriesBank (d : Nat) : Bank (d+18) := nextBanks d 16 (rs 8)

def ringSeriesCost (M : Nat) : Nat :=
  let U := M*M
  12*M+6+((24*U+40)*M+9*U+10)*M+1

theorem ringSeriesCost_poly {f : Nat → Nat} (p : StepPolynomial f) :
    StepPolynomial (fun n => ringSeriesCost (f n)) := by
  let c := StepPolynomial.constant
  let U := p.mul p
  let A := (((c 24).mul U).add (c 40)).mul p
  let B := (A.add ((c 9).mul U)).add (c 10)
  exact ((((c 12).mul p).add (c 6)).add (B.mul p)).add (c 1)

theorem ringSeriesAfter_runs {d : Nat} (s : Store d) (vertices copies : Bank d)
    (N B M : Nat) (n : s vertices = marks N) (b : s copies = marks B)
    (bounds : N ≤ M ∧ B ≤ M) :
    ∃ t ≤ ringSeriesCost M,
      (ringSeriesAfter vertices copies).Run (twoStores s (fun _ : Bank 16 => [])) t
        (twoStores s (allRingsStore B 0 (N*B) (numericCNFWire (allRingRows B N 0)).reverse)) := by
  let a : Store 16 := fun _ => []
  let q := put a (rr 0) (marks B)
  have X := pullBank_runs copies (rr 0) (rs 9) (by decide) s a rfl
  simp only [b,show a (rr 0) = [] from rfl,List.append_nil,marks_len] at X
  have Y := pullBank_runs vertices (rr 1) (rs 9) (by decide) s q rfl
  simp only [n,show q (rr 1) = [] from rfl,List.append_nil,marks_len] at Y
  let seed := put q (rr 1) (marks N)
  have S := changeOne_run (rs 4) (.push true) seed
  have fmt : put seed (rs 4) (StackOp.apply (.push true) (seed (rs 4))) = allRingsStore B N 0 [] := by
    funext i
    fin_cases i <;> rfl
  rw [fmt] at S
  let U := M*M
  have p : N*B ≤ U := Nat.mul_le_mul bounds.1 bounds.2
  obtain ⟨v,hv,Z⟩ := allRingsBlock_runs B N 0 U [] (by simpa only [Nat.zero_add] using p)
  rw [Nat.zero_add,List.append_nil] at Z
  refine ⟨(6*B+2)+((6*N+2)+(2+v)),?_,Block.seq_run X (Block.seq_run Y (lift_next_run s (Block.seq_run S Z)))⟩
  have hs := Nat.mul_le_mul_left (24*U+40) bounds.2
  have h := Nat.mul_le_mul (Nat.add_le_add_right (Nat.add_le_add_right hs (9*U)) 10) bounds.1
  change _ ≤ 12*M+6+((24*U+40)*M+9*U+10)*M+1
  change v ≤ ((24*U+40)*B+9*U+10)*N+1 at hv
  obtain ⟨_,_⟩ := bounds
  omega

#print axioms signedSizesAfter_runs
#print axioms ringSeriesAfter_runs

end WidthPaper.ReductionComplete.Normalize
