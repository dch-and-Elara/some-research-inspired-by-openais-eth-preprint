import SignedClockSite
import SignedTickAfter

set_option autoImplicit false

namespace WidthPaper.ReductionComplete.Normalize

open FinalHard.Blocks StackWire ReadTwo SignedLift

private def computeActualTick : Block 82 :=
  liftBlock (firstBanks 44 36) (tickAfter (d:=12) 6 10 7 11 12 13)

/-- Use actual physical branches and ordinary arithmetic to emit the exact
entry tick. This frame deliberately leaves both the original input and the
selected host and offset available for later fixed-cost use. -/
def clockFromDeadline : Block 82 := selectClockSite.seq computeActualTick

private theorem timePad (s : Store 12) :
    @twoStores 44 36 (twoStores s (emptyStore 30)) (emptyStore 36) =
      twoStores s (emptyStore 68) := by
  funext i
  by_cases h : i.val < 14
  · have a : i.val < 46 := by omega
    simp [twoStores,h,a]
  · by_cases a : i.val < 46 <;> simp [twoStores,h,a,emptyStore]

private theorem computeActualTick_runs (s : Store 12) (h w o f m : Nat)
    (rh : s 6 = marks h) (rw : s 10 = marks w) (ro : s 7 = marks o)
    (rf : s 11 = marks f) (rm : s 12 = marks m) :
    ∃ t ≤ tickAfterBudget h w o f m, computeActualTick.Run (twoStores s (emptyStore 68)) t
      (twoStores (put s 13 (marks (tickValue h w o f m)++s 13)) (emptyStore 68)) := by
  obtain ⟨t,ht,R⟩ := tickAfter_runs s 6 10 7 11 12 13 h w o f m rh rw ro rf rm
  have C := lift_first_run (emptyStore 36) R
  rw [timePad,timePad] at C
  exact ⟨t,ht,C⟩

theorem clockSite_bounds {N L T S Δ : Nat} {E : List (Fin N × Fin N)}
    (hS : 2≤S) (fit : ∀ v, degree E v≤Δ) (size : L+1=block S Δ)
    (H : OldHosts E T) (v : Fin N) (j : Fin (L+1)) :
    (clockSite hS fit size H v j).1 ≤ T ∧ (clockSite hS fit size H v j).2 ≤ E.length+1 := by
  unfold clockSite
  by_cases j0 : j.val=0
  · rw [if_pos j0]
    exact ⟨(H.first v).isLt.le,Nat.zero_le _⟩
  · rw [if_neg j0]
    dsimp only
    by_cases d : deadline hS fit size v j < E.length
    · rw [dif_pos d]
      exact ⟨(H.host ⟨_,d⟩).isLt.le,Nat.succ_le_succ d.le⟩
    · rw [dif_neg d]
      exact ⟨(H.last v).isLt.le,le_rfl⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2600000 in
theorem clockFromDeadline_runs (s : Store 12) (old : PathInstance) (path : old.ValidPath)
    (unit : old.UnitFree) {L S Δ : Nat} (hS : 2≤S)
    (fit : ∀ v, degree (oldSorted old path) v ≤ Δ) (size : L+1=block S Δ)
    (v : Fin old.n) (j : Fin (L+1))
    (bags : s 0 = (bagTable (numericBags old)).reverse)
    (edges : s 1 = (positiveRowsWire (scheduledEdges old path)).reverse)
    (rj : s 2 = marks j.val) (rv : s 3 = marks v.val)
    (rM : s 4 = marks (oldSorted old path).length)
    (rD : s 5 = marks (deadline hS fit size v j))
    (h6 : s 6 = []) (h7 : s 7 = []) (h8 : s 8 = []) (h9 : s 9 = [])
    (w : s 10 = marks ((oldSorted old path).length+2))
    (f : s 11 = marks (old.n*(L+1)+1)) (m : s 12 = marks (v.val*(L+1)+j.val)) :
    let E := oldSorted old path
    let H := hostsFromOldBags (oldEdges old) (oldBagsOf old) (oldBagsOf_cover old path)
      (oldEdges_loopless old unit)
    let site := clockSite hS fit size H v j
    let U := old.bags.length+(E.length+2)+(old.n*(L+1)+1)
    ∃ t ≤ selectClockBudget (numericBags old) (positiveRowsWire (scheduledEdges old path)).length
        old.n v.val (deadline hS fit size v j) E.length+tickAfterBudget U U U U U,
      clockFromDeadline.Run (twoStores s (emptyStore 68)) t
        (twoStores (put (put (put s 6 (marks site.1)) 7 (marks site.2)) 13
          (marks (enterTick hS fit size H v j).val++s 13)) (emptyStore 68)) := by
  dsimp only
  let E := oldSorted old path
  let H := hostsFromOldBags (oldEdges old) (oldBagsOf old) (oldBagsOf_cover old path)
    (oldEdges_loopless old unit)
  let site := clockSite hS fit size H v j
  let q := put (put s 6 (marks site.1)) 7 (marks site.2)
  let U := old.bags.length+(E.length+2)+(old.n*(L+1)+1)
  obtain ⟨a,ha,A⟩ := selectClockSite_runs s old path unit hS fit size v j bags edges rj rv rM rD
    h6 h7 h8 h9
  try dsimp only at A ha
  have orig13 : q 13 = s 13 :=
    (put_other _ (by decide) _).trans (put_other _ (by decide) _)
  have hh : q 6 = marks site.1 := (put_other _ (by decide) _).trans (put_here ..)
  have oo : q 7 = marks site.2 := put_here ..
  have ww : q 10 = marks (E.length+2) :=
    (put_other _ (by decide) _).trans ((put_other _ (by decide) _).trans w)
  have ff : q 11 = marks (old.n*(L+1)+1) :=
    (put_other _ (by decide) _).trans ((put_other _ (by decide) _).trans f)
  have mm : q 12 = marks (v.val*(L+1)+j.val) :=
    (put_other _ (by decide) _).trans ((put_other _ (by decide) _).trans m)
  obtain ⟨b,hb,B⟩ := computeActualTick_runs q site.1 (E.length+2) site.2 (old.n*(L+1)+1)
    (v.val*(L+1)+j.val) hh ww oo ff mm
  have eq := enterTick_as_scalar hS fit size H v j
  change (enterTick hS fit size H v j).val =
    tickValue site.1 (E.length+2) site.2 (old.n*(L+1)+1) (v.val*(L+1)+j.val) at eq
  rw [← eq,orig13] at B
  have bd := clockSite_bounds hS fit size H v j
  change site.1 ≤ old.bags.length ∧ site.2 ≤ E.length+1 at bd
  have mh : v.val*(L+1)+j.val ≤ old.n*(L+1) := by
    calc
      _ ≤ (v.val+1)*(L+1) := by rw [Nat.succ_mul]; have := j.isLt; omega
      _ ≤ _ := Nat.mul_le_mul_right _ v.isLt
  have cap := tickAfterBudget_bounded site.1 (E.length+2) site.2 (old.n*(L+1)+1)
    (v.val*(L+1)+j.val) U
    (by dsimp only [U]; omega) (by dsimp only [U]; omega) (by dsimp only [U]; omega)
    (by dsimp only [U]; omega) (by dsimp only [U]; omega)
  have upto := Nat.add_le_add ha (hb.trans cap)
  exact ⟨a+b,upto,Block.seq_run A B⟩

#print axioms clockFromDeadline_runs
end WidthPaper.ReductionComplete.Normalize
