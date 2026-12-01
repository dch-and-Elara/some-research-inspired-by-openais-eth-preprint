import SignedMatchingLoop
import SignedHostOrderAfter

set_option autoImplicit false

namespace WidthPaper.ReductionComplete.Normalize

open FinalHard.Blocks StackWire ReadTwo

private def prepareMatching (S : Nat) : Block 12 :=
  (copyForward 1 0 9).seq (pushMarks 10 S)

private theorem prepareMatching_runs (edges : Word) (B S : Nat) :
    (prepareMatching S).Run (matchingRegs [] edges B 0 0 []) (6*edges.length+2+(2*S+1))
      (matchingRegs edges edges B S 0 []) := by
  let s := matchingRegs [] edges B 0 0 []
  let q := matchingRegs edges edges B 0 0 []
  have A := copyForward_runs (1 : Bank 12) 0 9 (by decide) (by decide) (by decide) s rfl
  rw [show s 1 = edges from rfl,show s 0 = [] from rfl,List.append_nil,show put s 0 edges = q by
    funext j; fin_cases j <;> rfl] at A
  have R := pushMarks_run (10 : Bank 12) S q
  rw [show q 10 = [] from rfl,List.append_nil,show put q 10 (marks S) = matchingRegs edges edges B S 0 [] by
    funext j; fin_cases j <;> rfl] at R
  exact Block.seq_run A R

def matchingAfter {d : Nat} (table copies : Bank d) (S : Nat) : Block (d+32) :=
  (pullBackward table (matchMain 1) (matchMain 11) (matchMain 9)).seq
    ((pullBank copies (matchMain 2) (matchMain 9)).seq
      (liftBlock (nextBanks d 30) ((liftBlock matchMain (prepareMatching S)).seq matchingAll)))

def matchingOut (d : Nat) : Bank (d+32) := nextBanks d 30 (matchMain 8)

def matchingStageBudget (S U : Nat) : Nat :=
  21*U+2*S+8 + ((matchingStepBudget U+1)*U+1)

theorem matchingStepBudget_poly {f : Nat → Nat} (h : StepPolynomial f) :
    StepPolynomial (fun L => matchingStepBudget (f L)) := by
  let c := StepPolynomial.constant
  let H := (((c 36).mul h).add (c 170)).mul h
  let R := (((c 61).mul ((((c 6).mul ((h.add h).add h)).add (c 8)).add H))).add (c 21)
  let A := (((c 6).mul h).add (c 5)).mul h
  let M := (((c 61).mul ((((c 6).mul (h.add h)).add (c 6)).add A))).add (c 21)
  let W := (((c 2).mul (h.mul h)).add (c 1))
  exact ((((((c 2).mul R).add ((c 4).mul M)).add ((c 60).mul W)).add ((c 30).mul h)).add (c 100))

theorem matchingStageBudget_poly (S : Nat) {f : Nat → Nat} (h : StepPolynomial f) :
    StepPolynomial (fun L => matchingStageBudget S (f L)) := by
  let c := StepPolynomial.constant
  let p := (((c 21).mul h).add (c (2*S))).add (c 8)
  let m := (((matchingStepBudget_poly h).add (c 1)).mul h).add (c 1)
  exact p.add m

set_option maxHeartbeats 1800000 in
/-- Read the physical reverse host table, actually reverse its copy, and
write every matching row. No caller-supplied edge index, rank, or endpoint
in the new graph is used by the machine. -/
theorem matchingAfter_runs {d : Nat} (s : Store d) (table copies : Bank d)
    (E : List EdgeIds) (B S U : Nat)
    (raw : s table = (positiveRowsWire E).reverse) (readB : s copies = marks B)
    (loopless : ∀ e ∈ E, e.1 ≠ e.2) (fit : ∀ e ∈ E, e.1 ≤ U ∧ e.2 ≤ U)
    (cap : (positiveRowsWire E).length ≤ U ∧ B ≤ U ∧ S ≤ U) :
    ∃ t ≤ matchingStageBudget S U, ∃ q : Store (d+32),
      (matchingAfter table copies S).Run (twoStores s (emptyStore 30)) t q ∧
      q (matchingOut d) = (numericCNFWire (matchingRows E B S)).reverse ∧
      ∀ i : Bank d, q (firstBanks d 30 i) = s i := by
  let w := positiveRowsWire E
  let q := matchingFrame [] w 0 0 0 []
  let p := matchingFrame [] w B 0 0 []
  have A := pullBackward_runs table (matchMain 1) (matchMain 11) (matchMain 9)
    (by decide) (by decide) s (emptyStore 30) rfl rfl
  have first : put (emptyStore 30) (matchMain 1) w = q := by
    rw [show emptyStore 30 = twoStores (emptyStore 12) (emptyStore 16) from (@twoStores_empty 12 16).symm,
      twoStores_put_first]
    apply congrArg (fun k => twoStores k (emptyStore 16))
    funext j; fin_cases j <;> rfl
  rw [raw,List.length_reverse,List.reverse_reverse,show emptyStore 30 (matchMain 1) = [] from rfl,
    List.append_nil,first] at A
  have C := pullBank_runs copies (matchMain 2) (matchMain 9) (by decide) s q rfl
  have second : put q (matchMain 2) (marks B) = p := by
    rw [show q = twoStores (matchingRegs [] w 0 0 0 []) (emptyStore 16) from rfl,
      twoStores_put_first]
    apply congrArg (fun k => twoStores k (emptyStore 16))
    funext j; fin_cases j <;> rfl
  rw [readB,marks_len,show q (matchMain 2) = [] from rfl,List.append_nil,second] at C
  have R := lift_first_run (emptyStore 16) (prepareMatching_runs w B S)
  have cE := (edgeTape_lower E).trans cap.1
  obtain ⟨k,hk,T⟩ := matchingAll_runs E B S U [] loopless fit ⟨cap.1,cE,cap.2⟩
  rw [List.append_nil] at T
  have H := Block.seq_run A (Block.seq_run C (lift_next_run s (Block.seq_run R T)))
  refine ⟨(9*w.length+3)+(6*B+2+((6*w.length+2+(2*S+1))+k)),?_,_,H,?_,?_⟩
  · have hb := Nat.mul_le_mul_left (matchingStepBudget U+1) cE
    have hl : w.length ≤ U := cap.1
    unfold matchingStageBudget
    omega
  · exact (twoStores_right ..).trans ((twoStores_left ..).trans rfl)
  · intro i
    exact twoStores_left ..

#print axioms matchingAfter_runs
#print axioms matchingStageBudget_poly

end WidthPaper.ReductionComplete.Normalize

