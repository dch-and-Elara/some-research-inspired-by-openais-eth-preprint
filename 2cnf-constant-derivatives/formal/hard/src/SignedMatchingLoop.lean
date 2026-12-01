import SignedRankAfter
import SignedHostMachine
import DenseCollectKeys

set_option autoImplicit false

namespace WidthPaper.ReductionComplete.Normalize

open FinalHard.Blocks StackWire ReadTwo

def matchingPair (E : List EdgeIds) (d : Fin E.length) (B S : Nat) : EdgeIds :=
  (E[d].1*B+S*SignedLift.rankAt E d false, E[d].2*B+S*SignedLift.rankAt E d true+1)

def matchingRows (E : List EdgeIds) (B S : Nat) : Emitter.RawCNF :=
  List.ofFn fun d : Fin E.length => let v := matchingPair E d B S; positiveRow v.1 v.2

theorem rankAt_le_index (E : List EdgeIds) (d : Fin E.length) (side : Bool)
    (loopless : ∀ e ∈ E, e.1 ≠ e.2) : SignedLift.rankAt E d side ≤ d.val := by
  rw [← signedRankPrefix_exact E d side loopless]
  exact (List.length_filter_le ..).trans (by rw [List.length_take]; exact Nat.min_le_left ..)

def matchingRegs (cursor orig : Word) (B S i : Nat) (out : Word) : Store 12 :=
  fun j => if j=0 then cursor else if j=1 then orig else if j=2 then marks B else if j=8 then out
    else if j=10 then marks S else if j=13 then marks i else []

abbrev matchMain := firstBanks 12 16
def matchingFrame (cursor orig : Word) (B S i : Nat) (out : Word) : Store 30 :=
  twoStores (matchingRegs cursor orig B S i out) (emptyStore 16)

private def matchScratch : List (Bank 12) := [3,4,5,6,11,12]

private def writeMatchRegisters : Block 12 :=
  (assignBank 11 3 9).seq
    ((assignBank 12 4 9).seq (writePositivePair.seq
      ((clearSlots matchScratch).seq (changeOne 13 (.push true)))))

private def matchSet (s : Store 12) (u v a b x y : Nat) : Store 12 :=
  put (put (put (put (put (put s 3 (marks u)) 4 (marks v)) 5 (marks a)) 6 (marks b)) 11 (marks x)) 12 (marks y)

private theorem writeMatchRegisters_runs (cursor orig : Word) (B S i : Nat) (out : Word)
    (u v a b x y U F : Nat)
    (fit : u ≤ U ∧ v ≤ U ∧ a ≤ U ∧ b ≤ U) (pairs : x ≤ F ∧ y ≤ F) (uf : U ≤ F) :
    ∃ t ≤ 48*F+12*U+50,
      writeMatchRegisters.Run (matchSet (matchingRegs cursor orig B S i out) u v a b x y) t
        (matchingRegs cursor orig B S (i+1) ((numericRowWire (positiveRow x y)).reverse++out)) := by
  let s := matchSet (matchingRegs cursor orig B S i out) u v a b x y
  let q := put s 3 (marks x)
  let r := put q 4 (marks y)
  let w := (numericRowWire (positiveRow x y)).reverse++out
  let p := put r 8 w
  let cleaned := matchingRegs cursor orig B S i w
  have A := assignBank_runs (11 : Bank 12) 3 9 (by decide) (by decide) (by decide) s rfl
  have D := assignBank_runs (12 : Bank 12) 4 9 (by decide) (by decide) (by decide) q rfl
  rw [show s 3 = marks u from rfl,show s 11 = marks x from rfl,marks_len,marks_len] at A
  rw [show q 4 = marks v from rfl,show q 12 = marks y from rfl,marks_len,marks_len] at D
  let regs : Fin 3 → Nat := ![x,y,a]
  have vals : ∀ j : Fin 3, r (![3,4,5] j) = marks (regs j) := by
    intro j; fin_cases j <;> rfl
  have caps : ∀ j : Fin 3, regs j ≤ F := by
    intro j
    fin_cases j
    · exact pairs.1
    · exact pairs.2
    · exact fit.2.2.1.trans uf
  obtain ⟨m,hm,R⟩ := writeTruthRows_runs [[(0,true),(1,true)]] regs r vals rfl rfl F caps
    (by intro c hc; rcases List.mem_singleton.mp hc with rfl; decide)
  have rwire :
      numericCNFWire ([[(0,true),(1,true)]].map (List.map fun (j,z) => (regs j,z))) =
        numericRowWire (positiveRow x y) := by
    change _ ++ [] = _
    exact List.append_nil _
  rw [rwire,show r 8 = out from rfl] at R
  obtain ⟨c,hc,C⟩ := clearSlots_runs matchScratch p
  have cleared : clearState p matchScratch = cleaned := by
    funext j; fin_cases j <;> rfl
  have capC : c ≤ 3*(2*x+2*y+a+b)+7 := by
    simp only [show matchScratch = [3,4,5,6,11,12] from rfl,List.length_cons,List.length_nil,
      List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
      show p 3 = marks x from rfl,show p 4 = marks y from rfl,
      show p 5 = marks a from rfl,show p 6 = marks b from rfl,
      show p 11 = marks x from rfl,show p 12 = marks y from rfl,marks_len] at hc
    omega
  rw [cleared] at C
  have N := changeOne_run (13 : Bank 12) (.push true) cleaned
  have next : put cleaned 13 (StackOp.apply (.push true) (cleaned 13)) =
      matchingRegs cursor orig B S (i+1) w := by
    funext j; fin_cases j <;> rfl
  rw [next] at N
  simp only [List.length_singleton,Nat.mul_one] at hm
  refine ⟨(3*u+1+(6*x+2))+((3*v+1+(6*y+2))+(m+(c+2))),by omega,?_⟩
  exact Block.seq_run A (Block.seq_run D (Block.seq_run R (Block.seq_run C N)))

def matchingStep : Block 30 :=
  (liftBlock matchMain readPositivePair).seq
    ((portRankAfter 1 3 13 5).seq ((portRankAfter 1 4 13 6).seq
    ((appendProductAfter 3 2 11).seq ((appendProductAfter 5 10 11).seq
    ((appendProductAfter 4 2 12).seq ((appendProductAfter 6 10 12).seq
      (liftBlock matchMain ((changeOne 12 (.push true)).seq writeMatchRegisters))))))))

def matchCopyBound (U : Nat) : Nat := 2*(U*U)+1

def matchingStepBudget (U : Nat) : Nat :=
  2*rankAfterBudget U U U U+4*appendProductCost U U+60*matchCopyBound U+30*U+100

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
/-- Write the matching clause for one actual edge using both measured ranks
from the same active edge tape. The right endpoint alone gets the side bit. -/
theorem matchingStep_runs (E : List EdgeIds) (j : Fin E.length) (B S U : Nat)
    (tail out : Word) (loopless : ∀ e ∈ E, e.1 ≠ e.2)
    (fit : ∀ e ∈ E, e.1 ≤ U ∧ e.2 ≤ U)
    (cap : (positiveRowsWire E).length ≤ U ∧ E.length ≤ U ∧ B ≤ U ∧ S ≤ U) :
    let e := E[j]
    let v := matchingPair E j B S
    ∃ t ≤ matchingStepBudget U,
      matchingStep.Run
        (matchingFrame (numericRowWire (positiveRow e.1 e.2)++tail) (positiveRowsWire E) B S j.val out) t
        (matchingFrame tail (positiveRowsWire E) B S (j.val+1)
          ((numericRowWire (positiveRow v.1 v.2)).reverse++out)) := by
  dsimp only
  let w := positiveRowsWire E
  let e := E[j]
  let a := SignedLift.rankAt E j false
  let b := SignedLift.rankAt E j true
  let x := e.1*B+S*a
  let y := e.2*B+S*b+1
  let s := matchingRegs (numericRowWire (positiveRow e.1 e.2)++tail) w B S j.val out
  let q := matchingRegs tail w B S j.val out
  let m₀ := put (put q 3 (marks e.1)) 4 (marks e.2)
  let m₁ := put m₀ 5 (marks a)
  let m₂ := put m₁ 6 (marks b)
  let m₃ := put m₂ 11 (marks (e.1*B))
  let m₄ := put m₂ 11 (marks x)
  let m₅ := put m₄ 12 (marks (e.2*B))
  let m₆ := put m₄ 12 (marks (e.2*B+S*b))
  let m₇ := matchSet q e.1 e.2 a b x y
  let F := matchCopyBound U
  have bs : e.1 ≤ U ∧ e.2 ≤ U := fit _ (List.getElem_mem j.isLt)
  have jcap := j.isLt.le.trans cap.2.1
  have ac := (rankAt_le_index E j false loopless).trans jcap
  have bc := (rankAt_le_index E j true loopless).trans jcap
  have ux := Nat.mul_le_mul bs.1 cap.2.2.1
  have uy := Nat.mul_le_mul bs.2 cap.2.2.1
  have vx : S*a ≤ U*U := Nat.mul_le_mul cap.2.2.2 ac
  have vy : S*b ≤ U*U := Nat.mul_le_mul cap.2.2.2 bc
  have bx : x ≤ F := by dsimp only [x,F,matchCopyBound]; omega
  have byy : y ≤ F := by dsimp only [y,F,matchCopyBound]; omega
  have uu : U ≤ U*U := by
    cases U with
    | zero => exact le_rfl
    | succ U => exact Nat.le_mul_of_pos_right (U+1) (Nat.succ_pos U)
  have uf : U ≤ F := by
    change U ≤ 2*(U*U)+1
    omega
  have A := readPositivePair_runs s e tail rfl rfl rfl
  rw [show put (put (put s 0 tail) 3 (marks e.1)) 4 (marks e.2) = m₀ by
    funext i; fin_cases i <;> rfl] at A
  obtain ⟨t₁,T₁,P₁⟩ := portRankAfter_runs m₀ 1 3 13 5 E j false U loopless fit rfl rfl rfl
  obtain ⟨t₂,T₂,P₂⟩ := portRankAfter_runs m₁ 1 4 13 6 E j true U loopless fit rfl rfl rfl
  rw [show put m₀ 5 (marks a++m₀ 5) = m₁ by rw [show m₀ 5 = [] from rfl,List.append_nil]] at P₁
  rw [show put m₁ 6 (marks b++m₁ 6) = m₂ by rw [show m₁ 6 = [] from rfl,List.append_nil]] at P₂
  obtain ⟨t₃,T₃,P₃⟩ := appendProductAfter_runs m₂ 3 2 11 e.1 B rfl rfl
  obtain ⟨t₄,T₄,P₄⟩ := appendProductAfter_runs m₃ 5 10 11 a S rfl rfl
  obtain ⟨t₅,T₅,P₅⟩ := appendProductAfter_runs m₄ 4 2 12 e.2 B rfl rfl
  obtain ⟨t₆,T₆,P₆⟩ := appendProductAfter_runs m₅ 6 10 12 b S rfl rfl
  rw [show m₂ 11 = [] from rfl,List.append_nil] at P₃
  rw [show m₃ 11 = marks (e.1*B) from rfl,marks_concat,
    show a*S+e.1*B = x by dsimp only [x]; rw [Nat.mul_comm a S,Nat.add_comm],
    show put m₃ 11 (marks x) = m₄ from put_again ..] at P₄
  rw [show m₄ 12 = [] from rfl,List.append_nil] at P₅
  rw [show m₅ 12 = marks (e.2*B) from rfl,marks_concat,
    show b*S+e.2*B = e.2*B+S*b by rw [Nat.mul_comm b S,Nat.add_comm],
    show put m₅ 12 (marks (e.2*B+S*b)) = m₆ from put_again ..] at P₆
  have G := changeOne_run (12 : Bank 12) (.push true) m₆
  rw [show put m₆ 12 (StackOp.apply (.push true) (m₆ 12)) = m₇ by
    change put (put m₄ 12 (marks (e.2*B+S*b))) 12 (marks y) = m₇
    exact put_again ..] at G
  obtain ⟨f,hf,H⟩ := writeMatchRegisters_runs tail w B S j.val out e.1 e.2 a b x y U F
    ⟨bs.1,bs.2,ac,bc⟩ ⟨bx,byy⟩ uf
  have R₁ := T₁.trans (rankAfterBudget_mono w.length e.1 j.val U U U U U cap.1 bs.1 jcap le_rfl)
  have R₂ := T₂.trans (rankAfterBudget_mono w.length e.2 j.val U U U U U cap.1 bs.2 jcap le_rfl)
  have R₃ := T₃.trans (appendProductCost_mono e.1 B U U bs.1 cap.2.2.1)
  have R₄ := T₄.trans (appendProductCost_mono a S U U ac cap.2.2.2)
  have R₅ := T₅.trans (appendProductCost_mono e.2 B U U bs.2 cap.2.2.1)
  have R₆ := T₆.trans (appendProductCost_mono b S U U bc cap.2.2.2)
  refine ⟨2*(e.1+e.2)+12+(t₁+(t₂+(t₃+(t₄+(t₅+(t₆+(2+f))))))),?_,?_⟩
  · unfold matchingStepBudget
    dsimp only [F] at hf ⊢
    omega
  · exact Block.seq_run (lift_first_run (emptyStore 16) A) (Block.seq_run P₁
      (Block.seq_run P₂ (Block.seq_run P₃ (Block.seq_run P₄ (Block.seq_run P₅
        (Block.seq_run P₆ (lift_first_run (emptyStore 16) (Block.seq_run G H))))))))

def matchingAll : Block 30 := Block.loop (nonempty (matchMain 0)) matchingStep

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem matchingAll_suffix_runs (E es : List EdgeIds) (B S U i : Nat) (out : Word)
    (rest : E.drop i = es)
    (loopless : ∀ e ∈ E, e.1 ≠ e.2) (fit : ∀ e ∈ E, e.1 ≤ U ∧ e.2 ≤ U)
    (cap : (positiveRowsWire E).length ≤ U ∧ E.length ≤ U ∧ B ≤ U ∧ S ≤ U) :
    let W := positiveRowsWire E
    ∃ t ≤ (matchingStepBudget U+1)*es.length+1,
      matchingAll.Run (matchingFrame (positiveRowsWire es) W B S i out) t
        (matchingFrame [] W B S (i+es.length) ((numericCNFWire ((matchingRows E B S).drop i)).reverse++out)) := by
  dsimp only
  let W := positiveRowsWire E
  induction es generalizing i out with
  | nil =>
    have le : E.length ≤ i := by
      have h := congrArg List.length rest
      simp only [List.length_drop,List.length_nil] at h
      omega
    have m : (matchingRows E B S).drop i = [] := by
      apply List.drop_eq_nil_of_le
      simpa only [matchingRows,List.length_ofFn] using le
    have done : nonempty (matchMain 0) (tops (matchingFrame [] W B S i out)) = false := rfl
    refine ⟨1,by simp,?_⟩
    simpa only [m,show numericCNFWire [] = [] from rfl,List.reverse_nil,List.nil_append,List.length_nil,Nat.add_zero]
      using (show matchingAll.Run (matchingFrame [] W B S i out) 1 (matchingFrame [] W B S i out)
        from Block.loop_done done)
  | cons e es ih =>
    have hr := congrArg List.length rest
    simp only [List.length_drop,List.length_cons] at hr
    have lt : i < E.length := by omega
    have z := (List.drop_eq_getElem_cons lt).symm.trans rest
    have he : E[i] = e := (List.cons.inj z).1
    have bes : E.drop (i+1) = es := (List.cons.inj z).2
    let d : Fin E.length := ⟨i,lt⟩
    let v := matchingPair E d B S
    let out' := (numericRowWire (positiveRow v.1 v.2)).reverse++out
    obtain ⟨a,ha,A⟩ := matchingStep_runs E d B S U (positiveRowsWire es) out loopless fit cap
    have src : (E[d]) = e := he
    rw [src] at A
    obtain ⟨b,hb,C⟩ := ih (i+1) out' bes
    have go : nonempty (matchMain 0) (tops (matchingFrame (positiveRowsWire (e::es)) W B S i out)) = true := rfl
    have run := Block.loop_step go A C
    have nom : (matchingRows E B S).drop i = positiveRow v.1 v.2::(matchingRows E B S).drop (i+1) := by
      have f : i < (matchingRows E B S).length := by simpa only [matchingRows,List.length_ofFn] using lt
      rw [List.drop_eq_getElem_cons f]
      have at_i : (matchingRows E B S)[i]'f = positiveRow v.1 v.2 := by
        simp only [matchingRows,List.getElem_ofFn]
        rfl
      rw [at_i]
    refine ⟨a+b+1,by rw [List.length_cons,Nat.mul_succ]; omega,?_⟩
    rw [nom,show i+(e::es).length = i+1+es.length by simp only [List.length_cons]; omega]
    simpa only [numericCNFWire,List.flatMap_cons,List.reverse_append,List.append_assoc,out'] using run

theorem matchingAll_runs (E : List EdgeIds) (B S U : Nat) (out : Word)
    (loopless : ∀ e ∈ E, e.1 ≠ e.2) (fit : ∀ e ∈ E, e.1 ≤ U ∧ e.2 ≤ U)
    (cap : (positiveRowsWire E).length ≤ U ∧ E.length ≤ U ∧ B ≤ U ∧ S ≤ U) :
    let w := positiveRowsWire E
    ∃ t ≤ (matchingStepBudget U+1)*E.length+1,
      matchingAll.Run (matchingFrame w w B S 0 out) t
        (matchingFrame [] w B S E.length ((numericCNFWire (matchingRows E B S)).reverse++out)) := by
  simpa only [List.drop_zero,Nat.zero_add] using
    matchingAll_suffix_runs E E B S U 0 out List.drop_zero loopless fit cap

#print axioms matchingStep_runs
#print axioms matchingAll_runs

end WidthPaper.ReductionComplete.Normalize

