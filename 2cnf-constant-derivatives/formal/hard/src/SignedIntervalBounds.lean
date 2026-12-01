import SignedCompactSlots
import SignedIntervalStops
import SignedClearFields

set_option autoImplicit false

namespace WidthPaper.ReductionComplete.Normalize

open FinalHard.Blocks StackWire ReadTwo SignedLift CNFLayout

private abbrev rowLeft := firstBanks 30 86

private def incrementCandidate : Block 30 :=
  (copyForward 13 19 9).seq (changeOne 19 (.push true))

private def nextIsInterior (z : Tops 118) : Bool :=
  nonempty (rowLeft 13) z && yesAt (rowLeft 27) z

private def copyClose : Block 118 := placeCompactLocal (copyForward 16 18 9)

private def intervalSelect : Block 118 :=
  Block.test nextIsInterior (enterClockAfter (compactClock 19) 18) copyClose

/-- Compute both real interval endpoints. Test the physical local counter
and B, so the next entry is obtained only for nonanchor interior copies. -/
def intervalBounds : Block 118 :=
  (enterClockAfter (compactClock 13) 17).seq
    ((placeCompactLocal incrementCandidate).seq
      ((placeCompact12 (lessAfter (d:=30) 19 3 27)).seq
        (intervalSelect.seq (placeCompactLocal (clearFields [19,27])))))

private theorem incrementCandidate_runs (s : Store 30) (j : Nat)
    (r : s 13=marks j) (b : s 19=[]) (c : s 9=[]) :
    incrementCandidate.Run s (6*j+4) (put s 19 (marks (j+1))) := by
  let p := put s 19 (marks j)
  have A := copyForward_runs (13 : Bank 30) 19 9 (by decide) (by decide) (by decide) s c
  rw [r,b,marks_len,List.append_nil] at A
  have B := changeOne_run (19 : Bank 30) (.push true) p
  rw [show p 19=marks j from put_here ..,show StackOp.apply (.push true) (marks j)=marks (j+1) from rfl,
    show put p 19 (marks (j+1))=put s 19 (marks (j+1)) from put_again ..] at B
  simpa only [Nat.add_assoc,incrementCandidate] using Block.seq_run A B

private theorem intervalGate (s : Store 30) {L : Nat} (j : Fin (L+1))
    (r : s 13=marks j.val) (q : s 27=[decide (j.val+1<L+1)]) :
    nextIsInterior (tops (twoStores s (emptyStore 86))) =
      decide (j.val+1<L+1 ∧ j≠0) := by
  have left : nonempty (rowLeft 13) (tops (twoStores s (emptyStore 86))) = decide (j≠0) := by
    rw [read_nonempty,twoStores_left,r]
    by_cases e : j=0
    · subst j; rfl
    · have pos : j.val≠0 := fun h => e (Fin.ext h)
      obtain ⟨k,h⟩ := Nat.exists_eq_succ_of_ne_zero pos
      rw [h,decide_eq_true e]
      rfl
  have right : yesAt (rowLeft 27) (tops (twoStores s (emptyStore 86))) = decide (j.val+1<L+1) := by
    change ((twoStores s (emptyStore 86) (rowLeft 27)).head? == some true) = _
    rw [twoStores_left,q]
    cases decide (j.val+1<L+1) <;> rfl
  unfold nextIsInterior
  rw [left,right]
  apply Bool.eq_iff_iff.mpr
  simp [and_comm]

private theorem clearIntervalTemps (s : Store 30) (a b : Word) (j : Nat) (f : Bool)
    (t19 : s 19=[]) (t27 : s 27=[]) :
    let p := put (put s 17 a) 18 b
    let w := put (put p 19 (marks (j+1))) 27 [f]
    ∃ t  ≤  (3*(j+2)+1)*2+1, (clearFields ([19,27] : List (Bank 30))).Run w t p := by
  dsimp only
  let p := put (put s 17 a) 18 b
  let w := put (put p 19 (marks (j+1))) 27 [f]
  have cap : ∀ i ∈ ([19,27] : List (Bank 30)), (w i).length ≤ j+2 := by
    intro i h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl
    · rw [show w 19=marks (j+1) from (put_other _ (by decide) _).trans (put_here ..),marks_len]
      omega
    · rw [show w 27=[f] from put_here ..]
      change 1 ≤ j+2
      omega
  obtain ⟨t,ht,R⟩ := clearFields_runs [19,27] w (j+2) cap
  have e : clearedFields w [19,27]=p := by
    funext i
    by_cases t : i=19
    · subst i; simp only [clearedFields,List.mem_cons,true_or,if_true]
      exact ((put_other _ (by decide) _).trans ((put_other _ (by decide) _).trans t19)).symm
    · by_cases x : i=27
      · subst i; change [] = p 27
        exact ((put_other _ (by decide) _).trans ((put_other _ (by decide) _).trans t27)).symm
      · have same : w i=p i := (put_other _ x _).trans (put_other _ t _)
        simpa only [clearedFields,List.mem_cons,t,x,false_or,List.not_mem_nil,if_false] using same
  rw [e] at R
  exact ⟨t,ht,R⟩

def intervalBoundCost (oneEnter j B close : Nat) : Nat :=
  2*oneEnter+6*j+4+lessBudget (j+1) B+(6*close+2)+2+((3*(j+2)+1)*2+1)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4300000 in
/-- The clock cap is only a cost estimate on the reusable physical entry
subprogram. Its semantic inputs remain the real three tapes and counters. -/
theorem intervalBounds_runs (s : Store 30) (old : PathInstance) (path : old.ValidPath)
    (unit : old.UnitFree) {L S Δ : Nat}
    (hS : 2 ≤ S) (fit : ∀ v, degree (oldSorted old path) v ≤ Δ) (size : L+1=block S Δ)
    (v : Fin old.n) (j : Fin (L+1)) (src : CompactInputs s old path L S)
    (rv : s 11=marks v.val) (rj : s 13=marks j.val)
    (t17 : s 17=[]) (t18 : s 18=[]) (t19 : s 19=[]) (t27 : s 27=[]) (t9 : s 9=[])
    (close : s 16=marks (closeTick (L:=L) (compactHosts old path unit) v).val)
    (cap : Nat)
    (clockCap : ∀ (q : Store 30) (slot : Bank 30) (j' : Fin (L+1)), CompactInputs q old path L S →
      q 11=marks v.val → q slot=marks j'.val →
      compactEnterBudget q slot old path (L+1) v.val j'.val
        (deadline hS fit size v j') ≤ cap) :
    let H := hostsFromOldBags (oldEdges old) (oldBagsOf old) (oldBagsOf_cover old path)
      (oldEdges_loopless old unit)
    let W := timedWalk hS fit size H
    ∃ t ≤ intervalBoundCost cap j.val (L+1) (W.close v).val,
      intervalBounds.Run (twoStores s (emptyStore 86)) t
        (twoStores (put (put s 17 (marks (W.enter v j).val)) 18 (marks (stop W v j).val)) (emptyStore 86)) := by
  dsimp only
  let H := hostsFromOldBags (oldEdges old) (oldBagsOf old) (oldBagsOf_cover old path)
    (oldEdges_loopless old unit)
  let W := timedWalk hS fit size H
  let a := put s 17 (marks (W.enter v j).val)
  let b := put a 19 (marks (j.val+1))
  let bit := decide (j.val+1<L+1)
  let c := put b 27 [bit]
  let valClose := (W.close v).val
  let valStop := (stop W v j).val
  have cc : s 16=marks valClose := close
  obtain ⟨x,hx,X⟩ := compactEnter_runs s 13 17 old path unit hS fit size v j src rv rj
  rw [t17,List.append_nil] at X
  have hx' := hx.trans (clockCap s 13 j src rv rj)
  have inherit (i : Bank 30) (n17 : i ≠ 17) (n19 : i ≠ 19) (n27 : i ≠ 27) : c i=s i :=
    (put_other _ n27 _).trans ((put_other _ n19 _).trans (put_other _ n17 _))
  have preserve : CompactInputs c old path L S :=
    ((src.put 17 _ (by decide)).put 19 _ (by decide)).put 27 _ (by decide)
  have vert : c 11=marks v.val := (inherit 11 (by decide) (by decide) (by decide)).trans rv
  have slotRead : c 19=marks (j.val+1) := (put_other _ (by decide) _).trans (put_here ..)
  have cleanOut : c 18=[] := (inherit 18 (by decide) (by decide) (by decide)).trans t18
  have A := incrementCandidate_runs a j.val ((put_other _ (by decide) _).trans rj)
    ((put_other _ (by decide) _).trans t19) ((put_other _ (by decide) _).trans t9)
  have range : b 3=marks (L+1) := (put_other _ (by decide) _).trans ((put_other _ (by decide) _).trans src.size)
  obtain ⟨y,hy,Y⟩ := lessAfter_runs b 19 3 27 (j.val+1) (L+1) (put_here ..) range
  rw [show b 27=[] from (put_other _ (by decide) _).trans ((put_other _ (by decide) _).trans t27)] at Y
  have signal : nextIsInterior (tops (twoStores c (emptyStore 86))) =
      decide (j.val+1<L+1 ∧ j≠0) :=
    intervalGate c j ((inherit 13 (by decide) (by decide) (by decide)).trans rj) (put_here ..)
  have stopRun : ∃ u ≤ cap+(6*valClose+2)+1,
      intervalSelect.Run (twoStores c (emptyStore 86)) u
        (twoStores (put c 18 (marks valStop)) (emptyStore 86)) := by
    by_cases h : j.val+1<L+1 ∧ j≠0
    · let k : Fin (L+1) := ⟨j.val+1,h.1⟩
      obtain ⟨u,hu,U⟩ := compactEnter_runs c 19 18 old path unit hS fit size v k preserve vert slotRead
      rw [cleanOut,List.append_nil] at U
      have take := Block.test_yes (no:=copyClose) (signal.trans (decide_eq_true h)) U
      have e : valStop=(W.enter v k).val := congrArg Fin.val (interior_stop_exact W v j h.2 h.1)
      have lim := hu.trans (clockCap c 19 k preserve vert slotRead)
      exact ⟨u+1,by omega,by rw [e]; exact take⟩
    · have Z := copyForward_runs (16 : Bank 30) 18 9 (by decide) (by decide) (by decide) c
        ((inherit 9 (by decide) (by decide) (by decide)).trans t9)
      rw [show c 16=marks valClose from (inherit 16 (by decide) (by decide) (by decide)).trans cc,
        marks_len,cleanOut,List.append_nil] at Z
      have take := Block.test_no (yes:=enterClockAfter (compactClock 19) 18)
        (signal.trans (decide_eq_false h)) (placeCompactLocal_runs Z)
      have e : valStop=valClose := by
        change (stop W v j).val=(W.close v).val
        unfold stop
        rw [dif_neg h]
      exact ⟨(6*valClose+2)+1,by omega,by rw [e]; exact take⟩
  obtain ⟨u,hu,R⟩ := stopRun
  obtain ⟨q,hq,Q⟩ := clearIntervalTemps s (marks (W.enter v j).val) (marks valStop) j.val bit t19 t27
  have E : put (put (put a 18 (marks valStop)) 19 (marks (j.val+1))) 27 [bit] =
      put c 18 (marks valStop) := by
    dsimp only [c,b]
    calc
      _ = put (put (put a 19 (marks (j.val+1))) 18 (marks valStop)) 27 [bit] :=
        congrArg (fun w => put w 27 [bit]) (put_commute a 18 19 _ _ (by decide))
      _ = _ := put_commute _ 18 27 _ _ (by decide)
  rw [E] at Q
  have final := Block.seq_run X (Block.seq_run (placeCompactLocal_runs A)
    (Block.seq_run (placeCompact12_runs Y) (Block.seq_run R (placeCompactLocal_runs Q))))
  refine ⟨x+((6*j.val+4)+(y+(u+q))),?_,final⟩
  change _  ≤  intervalBoundCost cap j.val (L+1) valClose
  unfold intervalBoundCost
  omega

#print axioms intervalBounds_runs
end WidthPaper.ReductionComplete.Normalize
