import ScheduleRegularSections

set_option autoImplicit false

namespace WidthPaper.ReductionComplete.Normalize

open FinalHard.Blocks StackWire ReadTwo FinalTail

abbrev regularLocalGroup := firstBanks 100 2
abbrev regularCountGroup := nextBanks 100 2

def regularResultBank : Bank 104 := regularLocalGroup (eventBroadcast 8)

private abbrev phaseScratch : Bank 104 := regularLocalGroup (eventBroadcast 9)

private def sectionRoutes {d : Nat} (start left len lhs rhs : Bank d) : List (BankPull d 104 phaseScratch) :=
  [⟨start,regularLocalGroup (realizedEvent (eventOutput 3)),by decide⟩,
   ⟨left,regularCountGroup 0,by decide⟩,⟨len,regularLocalGroup (eventBroadcast 4),by decide⟩,
   ⟨lhs,regularLocalGroup (eventBroadcast 7),by decide⟩,⟨rhs,regularLocalGroup (eventBroadcast 10),by decide⟩]

def regularSectionAfter {d : Nat} (path middle : Bool) (start left len lhs rhs : Bank d) : Block (d+106) :=
  (pullPlan phaseScratch (sectionRoutes start left len lhs rhs)).seq
    (liftBlock (nextBanks d 104) (if path then singleRegularSection middle else regularBagLoop false middle))

private theorem flatBlank (a b : Nat) :
    (@twoStores a b (fun _ => []) (fun _ => [])) = fun _ => [] := by
  funext j
  unfold twoStores
  split <;> rfl

theorem regularSectionAfter_runs {d : Nat} (path middle : Bool) (s : Store d) (start left len lhs rhs : Bank d)
    (a n M : Nat) (l r : List Nat)
    (startRead : s start = marks a) (leftRead : s left = marks n) (lenRead : s len = marks l.length)
    (lhsRead : s lhs = (vertexRecords l).reverse) (rhsRead : s rhs = (vertexRecords r).reverse)
    (fit : a+n ≤ M) (same : l.length = r.length) :
    let locals := if path then pathBags a n else (ids a n).map fun j => [j]
    let last := if path then a+(n-1) else a+n
    ∃ u ≤ regularRowBudget M l r*n+6*(a+n+l.length+(vertexRecords l).length+(vertexRecords r).length)+13,
      (regularSectionAfter path middle start left len lhs rhs).Run
        (twoStores s (fun _ : Bank 104 => [])) u
        (twoStores s (twoStores (regularBagFrame last l r (bagTable (bandRows middle l r locals)).reverse)
          (regularFuelStore 0))) := by
  dsimp only
  let blank : Store 104 := fun _ => []
  let route := sectionRoutes start left len lhs rhs
  let z := twoStores (regularBagFrame a l r []) (regularFuelStore n)
  have A := pullPlan_runs phaseScratch route s blank rfl
  have b : blank =
      @twoStores 100 2 (@twoStores 86 12 (@twoStores 72 12 (fun _ => []) (fun _ => [])) (fun _ => []))
        (fun _ => []) := by rw [flatBlank,flatBlank,flatBlank]
  have fmt : pulledStore route s blank = z := by
    simp only [pulledStore,route,sectionRoutes,List.foldl_cons,List.foldl_nil,startRead,leftRead,lenRead,lhsRead,rhsRead,
      b,regularLocalGroup,regularCountGroup,realizedEvent,eventOutput,eventBroadcast,
      twoStores_put_first,twoStores_put_next,twoStores_left,twoStores_right]
    unfold z regularBagFrame
    congr 1
    · congr 1
      · congr 1
        funext j
        fin_cases j <;> first | rfl | (simp [put]; rfl)
      · funext j
        fin_cases j <;> first | rfl | (simp [put]; rfl)
    · funext j
      fin_cases j <;> first | rfl | (simp [put]; rfl)
  have time : pullPlanTime route s = 6*(a+n+l.length+(vertexRecords l).length+(vertexRecords r).length)+11 := by
    simp only [pullPlanTime,route,sectionRoutes,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
      startRead,leftRead,lenRead,lhsRead,rhsRead,marks_len,List.length_reverse]
    omega
  rw [fmt,time] at A
  cases path with
  | false =>
    obtain ⟨u,hu,B⟩ := regularBagLoop_runs false middle a n M l r [] fit same
    rw [markerRows_exact] at B
    simp only [List.append_nil] at B
    refine ⟨6*(a+n+l.length+(vertexRecords l).length+(vertexRecords r).length)+11+u,by omega,?_⟩
    exact Block.seq_run A (lift_next_run s B)
  | true =>
    obtain ⟨u,hu,B⟩ := singleRegularSection_runs middle a n M l r [] fit same
    simp only [List.append_nil] at B
    refine ⟨6*(a+n+l.length+(vertexRecords l).length+(vertexRecords r).length)+11+u,by omega,?_⟩
    exact Block.seq_run A (lift_next_run s B)

#print axioms regularSectionAfter_runs

end WidthPaper.ReductionComplete.Normalize

