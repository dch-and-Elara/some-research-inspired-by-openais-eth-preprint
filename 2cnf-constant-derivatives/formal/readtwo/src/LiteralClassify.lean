import EqualityScan
import EventTable

namespace WidthPaper.ReadTwo.Complete.PhysicalScheduler
open StackBlocks
set_option autoImplicit false
set_option maxHeartbeats 1600000

def lid (right : Bool) := if right then rightId else leftId
def signReg (right : Bool) := if right then rightSign else leftSign
def anchorFlag (right : Bool) := if right then rightAnchor else leftAnchor
def tipFlag (right : Bool) := if right then rightTip else leftTip

def classified (right : Bool) (r : Bank Word) : Bank Word :=
  if (r (signReg right)).isEmpty then r else
    StackBlocks.set (StackBlocks.set r (anchorFlag right) ((r (lid right) == r anchor)::r (anchorFlag right)))
      (tipFlag right) ((r (lid right) == r tip)::r (tipFlag right))

theorem classify_lane (right : Bool) (r : Bank Word) (t0 : r tmp = []) (q0 : r query = []) (o0 : r other = []) :
    ∃ t ≤ 34*((r (lid right)).length+(r anchor).length+(r tip).length+1),
      Exec (classify (lid right) (signReg right) (anchorFlag right) (tipFlag right)) r t (classified right r) := by
  cases sg : r (signReg right) with
  | nil =>
    have tst : occupied (signReg right) (tops r) = false := by simp [occupied,tops,sg]
    refine ⟨1+0,by omega,?_⟩
    simp only [classified,sg,List.isEmpty_nil,if_true]
    exact exe_no _ _ _ tst (exe_nil r)
  | cons s ss =>
    let flag := anchorFlag right
    let id := lid right
    let s₁ := StackBlocks.set r flag ((r id == r anchor)::r flag)
    have distinct (j : R) (h : j = tmp ∨ j = query ∨ j = other ∨ j = tip ∨ j = tipFlag right ∨ j = id) : j ≠ flag := by
      rcases h with h|h|h|h|h|h <;> subst j <;> cases right <;> decide
    have stable (j : R) (h : j ≠ flag) : s₁ j = r j := Function.update_of_ne h ..
    obtain ⟨a,ha,first⟩ := equal_keys r id anchor flag (by cases right <;> decide) (by cases right <;> decide)
      (by decide) (by decide) (by decide) (by cases right <;> decide) (by cases right <;> decide) t0 q0 o0
    have hti : s₁ tmp = [] := (stable _ (distinct _ (by simp))).trans t0
    have hq : s₁ query = [] := (stable _ (distinct _ (by simp))).trans q0
    have ho : s₁ other = [] := (stable _ (distinct _ (by simp))).trans o0
    obtain ⟨b,hb,second⟩ := equal_keys s₁ id tip (tipFlag right) (by cases right <;> decide)
      (by cases right <;> decide) (by decide) (by decide) (by decide)
      (by cases right <;> decide) (by cases right <;> decide) hti hq ho
    have hid := stable id (distinct _ (by simp))
    have htip := stable tip (distinct _ (by simp))
    have hflag := stable (tipFlag right) (distinct _ (by simp))
    rw [hid,htip,hflag] at second
    rw [hid,htip] at hb
    have tst : occupied (signReg right) (tops r) = true := by simp [occupied,tops,sg]
    refine ⟨1+(a+b)+1,?_,?_⟩
    · change _ ≤ 34*((r id).length+(r anchor).length+(r tip).length+1)
      omega
    · simp only [classified,sg,List.isEmpty_cons,Bool.false_eq_true,if_false]
      exact exe_yes _ _ _ tst (exe_append first second)

/-- Both actual literal classifications, without precomputed slot flags. -/
theorem classify_pair (r : Bank Word) (t0 : r tmp = []) (q0 : r query = []) (o0 : r other = []) :
    ∃ t ≤ 68*((r leftId).length+(r rightId).length+(r anchor).length+(r tip).length+1),
      Exec (classify leftId leftSign leftAnchor leftTip ++ classify rightId rightSign rightAnchor rightTip)
        r t (classified true (classified false r)) := by
  obtain ⟨a,ha,first⟩ := classify_lane false r t0 q0 o0
  have stable (j : R) (hn : j ≠ leftAnchor) (hn' : j ≠ leftTip) : classified false r j = r j := by
    unfold classified
    split
    · rfl
    · change Function.update (Function.update r leftAnchor _) leftTip _ j = _
      rw [Function.update_of_ne hn',Function.update_of_ne hn]
  obtain ⟨b,hb,second⟩ := classify_lane true (classified false r)
    ((stable _ (by decide) (by decide)).trans t0) ((stable _ (by decide) (by decide)).trans q0)
    ((stable _ (by decide) (by decide)).trans o0)
  change a ≤ 34*((r leftId).length+(r anchor).length+(r tip).length+1) at ha
  change b ≤ 34*((classified false r rightId).length+(classified false r anchor).length+(classified false r tip).length+1) at hb
  rw [stable rightId (by decide) (by decide),stable anchor (by decide) (by decide),stable tip (by decide) (by decide)] at hb
  exact ⟨a+b,by omega,exe_append first second⟩

#print axioms classify_pair
end WidthPaper.ReadTwo.Complete.PhysicalScheduler
