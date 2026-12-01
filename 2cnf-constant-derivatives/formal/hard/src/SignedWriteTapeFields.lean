import SignedCallFrame
import SignedReadInterval

set_option autoImplicit false

namespace WidthPaper.ReductionComplete.Normalize

open FinalHard.Blocks StackWire ReadTwo

private def emitOne : Block 12 := copyScalarAt 3 8 7 9 (by decide) (by decide) (by decide)

private def onePlan {d : Nat} (src : Bank d) : List (BankPull d 12 9) := [⟨src,3,by decide⟩]

def writeTapeOrdinal {d : Nat} (src dst : Bank d) : Block (d+14) :=
  callInstantiated emitOne 8 9 dst (onePlan src)

def writeTapeOrdinalCost (i : Nat) : Nat := callBound 12 (14*i+9)

theorem writeTapeOrdinal_runs {d : Nat} (s : Store d) (src dst : Bank d) (i : Nat)
    (input : s src=marks i) :
    ∃ t≤writeTapeOrdinalCost i,
      (writeTapeOrdinal src dst).Run (twoStores s (emptyStore 12)) t
        (twoStores (put s dst ((scalarRecord (.inr i)).reverse++s dst)) (emptyStore 12)) := by
  let P := onePlan src
  let a := put (emptyStore 12) 3 (marks i)
  let word := (scalarRecord (.inr i)).reverse
  let b := put a 8 word
  have shape : pulledStore P s (emptyStore 12)=a := by
    simp only [P,onePlan,pulledStore,List.foldl_cons,List.foldl_nil,input,
      show emptyStore 12 3=[] from rfl,List.append_nil,a]
  have R := copyScalarAt_runs (3 : Bank 12) 8 7 9 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) a i rfl rfl rfl
  rw [show a 8=[] from rfl,List.append_nil] at R
  have R' : emitOne.Run (pulledStore P s (emptyStore 12)) (8*i+6) b := by rw [shape]; exact R
  have U : pullPlanTime P s+(8*i+6) ≤ 14*i+9 := by
    simp only [P,onePlan,pullPlanTime,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,input,marks_len]
    omega
  obtain ⟨t,ht,S⟩ := callInstantiated_runs emitOne 8 9 dst P s b (8*i+6) (14*i+9)
    (by decide) rfl R' U
  rw [show b 8=word from put_here ..] at S
  exact ⟨t,ht,S⟩

private def recordPlan {d : Nat} (id enter stop : Bank d) : List (BankPull d 12 9) :=
  [⟨id,3,by decide⟩,⟨enter,4,by decide⟩,⟨stop,5,by decide⟩]

def writeTapeInterval {d : Nat} (id enter stop dst : Bank d) : Block (d+14) :=
  callInstantiated writeIntervalRecord 8 9 dst (recordPlan id enter stop)

def writeTapeIntervalCost (n a b : Nat) : Nat := callBound 12 (14*(n+a+b)+25)

theorem writeTapeInterval_runs {d : Nat} (s : Store d) (id enter stop dst : Bank d)
    (r : NumericInterval) (ri : s id=marks r.id) (ra : s enter=marks r.enterAt)
    (rb : s stop=marks r.stopAt) :
    ∃ t≤writeTapeIntervalCost r.id r.enterAt r.stopAt,
      (writeTapeInterval id enter stop dst).Run (twoStores s (emptyStore 12)) t
        (twoStores (put s dst (r.word.reverse++s dst)) (emptyStore 12)) := by
  let P := recordPlan id enter stop
  let a := put (put (put (emptyStore 12) 3 (marks r.id)) 4 (marks r.enterAt)) 5 (marks r.stopAt)
  let b := put a 8 r.word.reverse
  have shape : pulledStore P s (emptyStore 12)=a := by
    simp only [P,recordPlan,pulledStore,List.foldl_cons,List.foldl_nil,ri,ra,rb]
    funext j
    fin_cases j <;> first | rfl | exact List.append_nil _
  have R := writeIntervalRecord_runs a r.id r.enterAt r.stopAt rfl rfl rfl rfl rfl
  rw [show a 8=[] from rfl,List.append_nil] at R
  let numeric := r.id+r.enterAt+r.stopAt
  have R' : writeIntervalRecord.Run (pulledStore P s (emptyStore 12)) (8*numeric+18) b := by
    rw [shape]
    exact R
  have U : pullPlanTime P s+(8*numeric+18) ≤ 14*numeric+25 := by
    simp only [P,recordPlan,pullPlanTime,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
      ri,ra,rb,marks_len,numeric]
    omega
  obtain ⟨t,ht,S⟩ := callInstantiated_runs writeIntervalRecord 8 9 dst P s b (8*numeric+18)
    (14*numeric+25) (by decide) rfl R' U
  rw [show b 8=r.word.reverse from put_here ..] at S
  exact ⟨t,ht,S⟩

#print axioms writeTapeOrdinal_runs
#print axioms writeTapeInterval_runs
end WidthPaper.ReductionComplete.Normalize
