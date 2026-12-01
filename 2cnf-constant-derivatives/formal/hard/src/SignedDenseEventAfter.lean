import SignedDenseEventLoop

set_option autoImplicit false

namespace WidthPaper.ReductionComplete.Normalize.DenseBagScan
open FinalHard.Blocks StackWire ReadTwo SignedLift CopyParity.CNF CNFLayout

private def loads {d : Nat} (intervals events evCount horizon : Bank d) : List (BankPull d 36 35) :=
  [⟨intervals,0,by decide⟩,⟨events,1,by decide⟩,⟨evCount,2,by decide⟩,⟨horizon,4,by decide⟩]

/-- A read-only caller frame with fresh local scratch. The outputs are two distinct registers,
not specifications supplied to a later unmeasured formatter. -/
def after {d : Nat} (intervals events evCount horizon : Bank d) : Block (d+38) :=
  (pullPlan (35 : Bank 36) (loads intervals events evCount horizon)).seq
    (liftBlock (nextBanks d 36) scan)

def bagWord (d : Nat) : Bank (d+38) := nextBanks d 36 5
def bagCount (d : Nat) : Bank (d+38) := nextBanks d 36 6
def bound (U : Nat) : Nat := 24*U+9+((stepBudget U+1)*U+1)

theorem bound_poly : StepPolynomial bound := by
  let c := StepPolynomial.constant
  let n := StepPolynomial.identity
  exact (((c 24).mul n).add (c 9)).add ((((stepBudget_poly.add (c 1)).mul n).add (c 1)))

set_option maxHeartbeats 2400000 in
private theorem loaded {d : Nat} (s : Store d) (it es ec hor : Bank d)
    (xs : List NumericInterval) (ys : List Nat) (H : Nat)
    (ri : s it=(intervalTable xs).reverse) (re : s es=(vertexRecords ys).reverse)
    (rc : s ec=marks ys.length) (rh : s hor=marks H) :
    pulledStore (loads it es ec hor) s (emptyStore 36) =
      framed (bodyStore (intervalTable xs).reverse (vertexRecords ys).reverse ys.length 0 H [] 0 []) := by
  simp only [pulledStore,loads,List.foldl_cons,List.foldl_nil,ri,re,rc,rh]
  rw [show emptyStore 36 0=[] from rfl,List.append_nil,
    show put (emptyStore 36) 0 (intervalTable xs).reverse 1=[] from rfl,List.append_nil,
    show put (put (emptyStore 36) 0 (intervalTable xs).reverse) 1 (vertexRecords ys).reverse 2=[] from rfl,
    List.append_nil,
    show put (put (put (emptyStore 36) 0 (intervalTable xs).reverse) 1 (vertexRecords ys).reverse)
       2 (marks ys.length) 4=[] from rfl,List.append_nil]
  funext j; fin_cases j <;> rfl

/-- Physically scan the entire horizon, not a precomputed sorted event list. On the given
real reverse tapes the machine writes the exact bag table in the prescribed enumeration order,
counts it, and keeps every caller bank untouched. There is no externally provided membership witness
and no external bounds on individual IDs/ticks; bounds follow from those physical tape contents. -/
theorem after_runs {d : Nat} (s : Store d) (it es ec hor : Bank d)
    (xs : List NumericInterval) (ys : List Nat) (H U : Nat)
    (cap : boundedStore s U)
    (ri : s it=(intervalTable xs).reverse) (re : s es=(vertexRecords ys).reverse)
    (rc : s ec=marks ys.length) (rh : s hor=marks H) :
    ∃ t ≤ bound U, ∃ r : Store (d+38),
      (after it es ec hor).Run (twoStores s (emptyStore 36)) t r ∧
      r (bagWord d)=(bagTable (rows xs ys 0 H)).reverse ∧
      r (bagCount d)=marks (rows xs ys 0 H).length ∧
      (∀ j, r (firstBanks d 36 j)=s j) := by
  have iLen := cap it
  have eLen := cap es
  have cLen := cap ec
  have hLen := cap hor
  rw [ri,List.length_reverse] at iLen
  rw [re,List.length_reverse] at eLen
  rw [rc,marks_len] at cLen
  rw [rh,marks_len] at hLen
  have I := intervalCaps xs
  have fit (r : NumericInterval) (h : r∈xs) : r.id ≤ U ∧ r.enterAt ≤ U ∧ r.stopAt ≤ U := by
    obtain ⟨i,a,b⟩ := I.2 r h
    exact ⟨i.trans iLen,a.trans iLen,b.trans iLen⟩
  have event (v : Nat) (h : v∈ys) : v ≤ U := (eventCaps ys v h).trans eLen
  have A := pullPlan_runs (35 : Bank 36) (loads it es ec hor) s (emptyStore 36) rfl
  rw [loaded s it es ec hor xs ys H ri re rc rh] at A
  have time : pullPlanTime (loads it es ec hor) s ≤ 24*U+9 := by
    simp only [pullPlanTime,loads,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
      ri,re,rc,rh,marks_len,List.length_reverse]
    omega
  obtain ⟨v,hv,B⟩ := scan_runs xs ys H U fit event iLen eLen (I.1.trans iLen) cLen 0 [] 0 (by omega)
  rw [List.append_nil,Nat.zero_add,Nat.zero_add] at B
  have C := Block.seq_run A (lift_next_run s B)
  refine ⟨_,?_,_,C,(twoStores_right ..).trans rfl,(twoStores_right ..).trans rfl,fun _ => twoStores_left ..⟩
  have lim := Nat.mul_le_mul_left (stepBudget U+1) hLen
  unfold bound
  omega

theorem after_compact {N L T M d : Nat} (W : Walk (Fin N) L T) (edge : Fin M → Fin T)
    (s : Store d) (it es ec hor : Bank d) (U : Nat) (cap : boundedStore s U)
    (ri : s it=(intervalTable (scheduleIntervals W)).reverse)
    (re : s es=(vertexRecords (scheduleEndpoints W edge)).reverse)
    (rc : s ec=marks (scheduleEndpoints W edge).length) (rh : s hor=marks T) :
    let bs := (List.ofFn (explicitBag (compactWalk W edge))).map
      (List.map (fun p => (numbering N L p).val))
    ∃ t ≤ bound U, ∃ r : Store (d+38),
      (after it es ec hor).Run (twoStores s (emptyStore 36)) t r ∧
      r (bagWord d)=(bagTable bs).reverse ∧ r (bagCount d)=marks bs.length ∧
      (∀ j, r (firstBanks d 36 j)=s j) := by
  dsimp only
  rw [← rows_compact]
  exact after_runs s it es ec hor _ _ T U cap ri re rc rh

#print axioms bound_poly
#print axioms after_runs
#print axioms after_compact

end WidthPaper.ReductionComplete.Normalize.DenseBagScan