import SignedTickArithmetic

set_option autoImplicit false

namespace WidthPaper.ReductionComplete.Normalize

open FinalHard.Blocks StackWire ReadTwo

private abbrev timeLocal := firstBanks 12 16

private def timePlan {d : Nat} (hs ws os fs ms : Bank d) : List (BankPull d 30 (timeLocal 9)) :=
  [⟨hs,timeLocal 0,by decide⟩,⟨ws,timeLocal 1,by decide⟩,⟨os,timeLocal 2,by decide⟩,
   ⟨fs,timeLocal 3,by decide⟩,⟨ms,timeLocal 4,by decide⟩]

private def timeInput (h w o f m : Nat) : Store 12 :=
  put (put (put (put (put (emptyStore 12) 0 (marks h)) 1 (marks w)) 2 (marks o))
    3 (marks f)) 4 (marks m)

/-- Append the exact tick to a physically external bank; the input registers
are retained and every scratch bank is cleared and charged before reuse. -/
def tickAfter {d : Nat} (hs ws os fs ms dst : Bank d) : Block (d+32) :=
  let L := pullPlan (timeLocal 9) (timePlan hs ws os fs ms)
  (L.seq (liftBlock (nextBanks d 30) emitTick)).seq
    (extractScratch (k:=30) (timeLocal 8) (timeLocal 9) dst)

def tickAfterBudget (h w o f m : Nat) : Nat :=
  103*(6*(h+w+o+f+m)+11+tickCost h w o f m)+35

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2300000 in
theorem tickAfter_runs {d : Nat} (s : Store d) (hs ws os fs ms dst : Bank d) (h w o f m : Nat)
    (rh : s hs = marks h) (rw : s ws = marks w) (ro : s os = marks o) (rf : s fs = marks f)
    (rm : s ms = marks m) :
    ∃ t ≤ tickAfterBudget h w o f m,
      (tickAfter hs ws os fs ms dst).Run (twoStores s (emptyStore 30)) t
        (twoStores (put s dst (marks (tickValue h w o f m)++s dst)) (emptyStore 30)) := by
  let L := timePlan hs ws os fs ms
  let x := timeInput h w o f m
  let p := twoStores x (emptyStore 16)
  let y := put x 8 (marks (tickValue h w o f m))
  let q := twoStores y (emptyStore 16)
  have A := pullPlan_runs (timeLocal 9) L s (emptyStore 30) rfl
  have shape : pulledStore L s (emptyStore 30) = p := by
    simp only [L,timePlan,pulledStore,List.foldl_cons,List.foldl_nil,rh,rw,ro,rf,rm]
    funext j
    fin_cases j <;> (first | rfl | exact List.append_nil _)
  have c : pullPlanTime L s = 6*(h+w+o+f+m)+11 := by
    simp only [L,timePlan,pullPlanTime,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
      rh,rw,ro,rf,rm,marks_len]
    omega
  rw [shape,c] at A
  obtain ⟨u,hu,B⟩ := emitTick_runs x h w o f m rfl rfl rfl rfl rfl rfl rfl
  rw [show x 8=[] from rfl,List.append_nil] at B
  have B' : emitTick.Run p u q := B
  have C := Block.seq_run A (lift_next_run s B')
  let U := 6*(h+w+o+f+m)+11+tickCost h w o f m
  have cap : 6*(h+w+o+f+m)+11+u ≤ U := by dsimp only [U]; omega
  have bounded : boundedStore q U := fun j => (right_growth C j).trans cap
  have clean : q (timeLocal 9) = [] := (twoStores_left ..).trans rfl
  have read : q (timeLocal 8) = marks (tickValue h w o f m) :=
    (twoStores_left ..).trans (put_here ..)
  obtain ⟨t,ht,F⟩ := extractScratch_runs (timeLocal 8) (timeLocal 9) dst
      (by decide) s q clean U bounded
  rw [read] at F
  exact ⟨6*(h+w+o+f+m)+11+u+t,by change _ ≤ 103*U+35; omega,Block.seq_run C F⟩

theorem tickAfterBudget_bounded (h w o f m U : Nat)
    (bh : h ≤ U) (bw : w ≤ U) (bo : o ≤ U) (bf : f ≤ U) (bm : m ≤ U) :
    tickAfterBudget h w o f m ≤ tickAfterBudget U U U U U := by
  have e : h*w+o ≤ U*U+U := Nat.add_le_add (Nat.mul_le_mul bh bw) bo
  have b₁ := appendProductCost_mono h w U U bh bw
  have b₂ := appendProductCost_mono (h*w+o) f (U*U+U) U e bf
  unfold tickAfterBudget tickCost
  omega

#print axioms tickAfter_runs
#print axioms tickAfterBudget_bounded
end WidthPaper.ReductionComplete.Normalize
