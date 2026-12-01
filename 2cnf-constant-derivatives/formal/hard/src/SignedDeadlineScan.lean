import SignedOrderedComparison
import SignedHostMachine
import DenseCollectKeys

set_option autoImplicit false

namespace WidthPaper.ReductionComplete.Normalize

open FinalHard.Blocks StackWire ReadTwo

def withinSlots (lo hi u : Nat) : Bool := !decide (u<lo) && decide (u<hi)
def routeHit (lo hi : Nat) (e : EdgeIds) : Bool :=
  withinSlots lo hi e.1 || withinSlots lo hi e.2

def firstRoute (lo hi : Nat) : List EdgeIds → Nat
  | [] => 0
  | e::es => if routeHit lo hi e then 0 else firstRoute lo hi es+1

theorem firstRoute_le (lo hi : Nat) (es : List EdgeIds) : firstRoute lo hi es ≤ es.length := by
  induction es with
  | nil => exact le_rfl
  | cons e es ih =>
    cases r : routeHit lo hi e
    · simpa only [firstRoute,r,if_false,List.length_cons] using Nat.succ_le_succ ih
    · simp [firstRoute,r]

theorem firstRoute_spec (lo hi : Nat) (es : List EdgeIds) :
    (∀ i, i < firstRoute lo hi es → ∀ h : i < es.length, routeHit lo hi es[i] = false) ∧
    (∀ h : firstRoute lo hi es < es.length, routeHit lo hi es[firstRoute lo hi es] = true) := by
  induction es with
  | nil =>
    constructor
    · intro i _ h; exact (Nat.not_lt_zero _ h).elim
    · intro h; exact (Nat.not_lt_zero _ h).elim
  | cons e es ih =>
    constructor
    · intro i lt h
      cases he : routeHit lo hi e
      · cases i with
        | zero => exact he
        | succ j =>
          apply ih.1
          simpa [firstRoute,he] using lt
      · exact (Nat.not_lt_zero _ (by simpa only [firstRoute,he,if_true] using lt)).elim
    · intro h
      cases he : routeHit lo hi e
      · have hh : firstRoute lo hi es < es.length := by simpa [firstRoute,he] using h
        simpa [firstRoute,he] using ih.2 hh
      · simp [firstRoute,he]

def deadlineRegs (w : Word) (lo hi i : Nat) (found : Bool) : Store 12 :=
  fun j => if j=0 then w else if j=5 then marks lo else if j=10 then marks hi
    else if j=13 then marks i else if j=8 then marks found.toNat else []

abbrev deadlineMain := firstBanks 12 12
def deadlineFrame (w : Word) (lo hi i : Nat) (found : Bool) : Store 26 :=
  twoStores (deadlineRegs w lo hi i found) (emptyStore 12)

private def hitFromFlags (top : Tops 12) : Bool :=
  ((!yesAt 1 top) && yesAt 2 top) || ((!yesAt 6 top) && yesAt 7 top)

private def markOrAdvance : Block 12 :=
  Block.atom fun top j =>
    if j=8 && hitFromFlags top then .push true
    else if j=13 && !(hitFromFlags top) then .push true else .keep

private def deadlineScratch : List (Bank 12) := [1,2,3,4,6,7]

private def deadlineReady (s : Store 12) (u v lo hi : Nat) : Store 12 :=
  let p := put (put s 3 (marks u)) 4 (marks v)
  put (put (put (put p 1 [decide (u<lo)]) 2 [decide (u<hi)]) 6 [decide (v<lo)]) 7 [decide (v<hi)]

private theorem markOrAdvance_runs (tail : Word) (e : EdgeIds) (lo hi i U : Nat)
    (fit : e.1 ≤ U ∧ e.2 ≤ U) :
    ∃ t ≤ 6*U+24, (markOrAdvance.seq (clearSlots deadlineScratch)).Run
      (deadlineReady (deadlineRegs tail lo hi i false) e.1 e.2 lo hi) t
      (deadlineRegs tail lo hi (if routeHit lo hi e then i else i+1) (routeHit lo hi e)) := by
  let h := routeHit lo hi e
  let s := deadlineReady (deadlineRegs tail lo hi i false) e.1 e.2 lo hi
  let r := deadlineRegs tail lo hi (if h then i else i+1) h
  let q := put (put s 8 (marks h.toNat)) 13 (marks (if h then i else i+1))
  have fl : hitFromFlags (tops s) = h := by
    have bit (b : Bool) : (some b == some true) = b := by cases b <;> rfl
    change (((!(some (decide (e.1<lo)) == some true)) && (some (decide (e.1<hi)) == some true)) ||
      ((!(some (decide (e.2<lo)) == some true)) && (some (decide (e.2<hi)) == some true))) = h
    simp only [bit,routeHit,withinSlots,h]
  have A := Block.atom_run (k:=12) (fun top j =>
    if j=8 && hitFromFlags top then .push true
    else if j=13 && !(hitFromFlags top) then .push true else .keep) s
  have fmt :
      update (fun j => if j=8 && hitFromFlags (tops s) then .push true
        else if j=13 && !(hitFromFlags (tops s)) then .push true else .keep) s = q := by
    rw [fl]
    dsimp only [q]
    cases h <;> funext j <;> fin_cases j <;> rfl
  rw [fmt] at A
  obtain ⟨c,hc,C⟩ := clearSlots_runs deadlineScratch q
  have clear : clearState q deadlineScratch = r := by
    funext j; fin_cases j <;> rfl
  rw [clear] at C
  have cb : c ≤ 3*(e.1+e.2+4)+7 := by
    simp only [show deadlineScratch = [1,2,3,4,6,7] from rfl,
      List.length_cons,List.length_nil,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
      show q 1 = [decide (e.1<lo)] from rfl,show q 2 = [decide (e.1<hi)] from rfl,
      show q 6 = [decide (e.2<lo)] from rfl,show q 7 = [decide (e.2<hi)] from rfl,
      show q 3 = marks e.1 from rfl,show q 4 = marks e.2 from rfl,marks_len] at hc
    omega
  exact ⟨2+c,by omega,Block.seq_run A C⟩

def deadlineStep : Block 26 :=
  (liftBlock deadlineMain readPositivePair).seq
    ((lessAfter 3 5 1).seq ((lessAfter 3 10 2).seq
      ((lessAfter 4 5 6).seq ((lessAfter 4 10 7).seq
      (liftBlock deadlineMain (markOrAdvance.seq (clearSlots deadlineScratch)))))))

def deadlineStepBudget (U : Nat) : Nat := 4*lessBudget U U+10*U+36

set_option maxRecDepth 4096 in
theorem deadlineStep_runs (tail : Word) (e : EdgeIds) (lo hi i U : Nat)
    (fit : e.1 ≤ U ∧ e.2 ≤ U ∧ lo ≤ U ∧ hi ≤ U) :
    ∃ t ≤ deadlineStepBudget U, deadlineStep.Run
      (deadlineFrame (numericRowWire (positiveRow e.1 e.2)++tail) lo hi i false) t
      (deadlineFrame tail lo hi (if routeHit lo hi e then i else i+1) (routeHit lo hi e)) := by
  let s := deadlineRegs (numericRowWire (positiveRow e.1 e.2)++tail) lo hi i false
  let p := deadlineRegs tail lo hi i false
  let a := put (put p 3 (marks e.1)) 4 (marks e.2)
  let b := put a 1 [decide (e.1<lo)]
  let c := put b 2 [decide (e.1<hi)]
  let d := put c 6 [decide (e.2<lo)]
  have read := readPositivePair_runs s e tail rfl rfl rfl
  rw [show put (put (put s 0 tail) 3 (marks e.1)) 4 (marks e.2) = a by funext j; fin_cases j <;> rfl] at read
  obtain ⟨t₁,h₁,P₁⟩ := lessAfter_runs a 3 5 1 e.1 lo rfl rfl
  obtain ⟨t₂,h₂,P₂⟩ := lessAfter_runs b 3 10 2 e.1 hi rfl rfl
  obtain ⟨t₃,h₃,P₃⟩ := lessAfter_runs c 4 5 6 e.2 lo rfl rfl
  obtain ⟨t₄,h₄,P₄⟩ := lessAfter_runs d 4 10 7 e.2 hi rfl rfl
  obtain ⟨t₅,h₅,P₅⟩ := markOrAdvance_runs tail e lo hi i U ⟨fit.1,fit.2.1⟩
  have B₁ := h₁.trans (lessBudget_mono e.1 lo U fit.1 fit.2.2.1)
  have B₂ := h₂.trans (lessBudget_mono e.1 hi U fit.1 fit.2.2.2)
  have B₃ := h₃.trans (lessBudget_mono e.2 lo U fit.2.1 fit.2.2.1)
  have B₄ := h₄.trans (lessBudget_mono e.2 hi U fit.2.1 fit.2.2.2)
  refine ⟨2*(e.1+e.2)+12+(t₁+(t₂+(t₃+(t₄+t₅)))),by unfold deadlineStepBudget; omega,?_⟩
  exact Block.seq_run (lift_first_run (emptyStore 12) read) (Block.seq_run P₁
    (Block.seq_run P₂ (Block.seq_run P₃ (Block.seq_run P₄ (lift_first_run (emptyStore 12) P₅)))))

private def wantPort (top : Tops 26) : Bool :=
  nonempty (deadlineMain 0) top && !(nonempty (deadlineMain 8) top)

def deadlineSearch : Block 26 := Block.loop wantPort deadlineStep

/-- Scan the actual matching stream. Stop at the first eligible edge, or
return the true stream length as the group-exit sentinel. -/
theorem deadlineSearch_runs (es : List EdgeIds) (lo hi i U : Nat)
    (fit : ∀ e ∈ es, e.1 ≤ U ∧ e.2 ≤ U) (hl : lo ≤ U) (hh : hi ≤ U) :
    let k := firstRoute lo hi es
    ∃ t ≤ (deadlineStepBudget U+1)*es.length+1,
      deadlineSearch.Run (deadlineFrame (positiveRowsWire es) lo hi i false) t
        (deadlineFrame (positiveRowsWire (es.drop (k+1))) lo hi (i+k) (decide (k<es.length))) := by
  dsimp only
  induction es generalizing i with
  | nil =>
    have stop : wantPort (tops (deadlineFrame [] lo hi i false)) = false := rfl
    refine ⟨1,by simp,?_⟩
    simpa [firstRoute] using
      (show deadlineSearch.Run (deadlineFrame [] lo hi i false) 1 (deadlineFrame [] lo hi i false)
        from Block.loop_done stop)
  | cons e es ih =>
    let w := positiveRowsWire es
    obtain ⟨t,ht,A⟩ := deadlineStep_runs w e lo hi i U
      ⟨(fit e List.mem_cons_self).1,(fit e List.mem_cons_self).2,hl,hh⟩
    have yes : wantPort (tops (deadlineFrame (positiveRowsWire (e::es)) lo hi i false)) = true := rfl
    cases h : routeHit lo hi e
    · simp only [h,Bool.false_eq_true,if_false] at A
      obtain ⟨r,hr,B⟩ := ih (i+1) (fun x hx => fit x (List.mem_cons_of_mem _ hx))
      simp only [firstRoute,h,Bool.false_eq_true,if_false,List.length_cons,Nat.add_one,Nat.succ_lt_succ_iff,
        List.drop_succ_cons] 
      rw [show i+(firstRoute lo hi es).succ = i+1+firstRoute lo hi es by omega]
      have hr' : r ≤ (deadlineStepBudget U).succ*es.length+1 := hr
      exact ⟨t+r+1,by simp only [Nat.mul_succ]; omega,Block.loop_step yes A B⟩
    · rw [h] at A
      have stop : wantPort (tops (deadlineFrame w lo hi i true)) = false := by
        change (w.head?.isSome && !([true] : Word).head?.isSome) = false
        simp
      simp only [firstRoute,h,if_true,Nat.zero_add,List.drop_succ_cons,List.drop_zero,Nat.add_zero,
        List.length_cons,Nat.zero_lt_succ,decide_true]
      exact ⟨t+2,by rw [Nat.mul_succ]; omega,Block.loop_step yes A (Block.loop_done stop)⟩

#print axioms firstRoute_spec
#print axioms deadlineSearch_runs

end WidthPaper.ReductionComplete.Normalize

