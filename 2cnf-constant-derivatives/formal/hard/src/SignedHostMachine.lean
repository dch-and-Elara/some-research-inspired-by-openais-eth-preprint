import SignedMachineScope
import SignedHostBuckets
import ScheduleEdgeTest

set_option autoImplicit false

namespace WidthPaper.ReductionComplete.Normalize

open FinalHard.Blocks StackWire ReadTwo

def hostOrdinal (bags : List (List Nat)) (e : EdgeIds) : Nat :=
  firstCommon (bags.map fun b => decide (e.1 ∈ b)) (bags.map fun b => decide (e.2 ∈ b))

theorem firstCommon_le_left (xs ys : Word) : firstCommon xs ys ≤ xs.length := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp [firstCommon]
  | cons x xs ih =>
    cases ys with
    | nil => exact Nat.zero_le _
    | cons y ys =>
      by_cases h : (x && y) = true
      · simp [firstCommon,h]
      · simpa [firstCommon,h] using Nat.succ_le_succ (ih ys)

theorem hostOrdinal_bound (bags : List (List Nat)) (e : EdgeIds) :
    hostOrdinal bags e ≤ bags.length := by
  simpa only [hostOrdinal,List.length_map] using
    firstCommon_le_left (bags.map fun b => decide (e.1 ∈ b)) (bags.map fun b => decide (e.2 ∈ b))

/-- Compute and test the earliest host from the exact old bags and
numeric endpoints held by the enclosing machine. No host tape is supplied. -/
def pairHostTest {d : Nat} (bags u v goal flag : Bank d) : Block (d+60) :=
  let f := firstBanks d 44
  let H := liftBlock (firstBanks (d+46) 12) (pairHostAfter bags u v)
  (H.seq (comparePulled (pairHostBank d) (f goal))).seq
    (extractScratch (d:=d) (k:=58) 58 55 flag)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1600000 in
theorem pairHostTest_runs {d : Nat} (s : Store d) (table u v goal flag : Bank d)
    (bags : List (List Nat)) (e : EdgeIds) (i M : Nat)
    (raw : s table = (bagTable bags).reverse) (x : s u = marks e.1) (y : s v = marks e.2)
    (read : s goal = marks i) (fit : ∀ b ∈ bags, ∀ j ∈ b, j ≤ M) :
    let K := pairHostCost bags e.1 e.2 M+10*(bags.length+i)+39
    ∃ t ≤ 187*K+63,
      (pairHostTest table u v goal flag).Run (twoStores s (emptyStore 58)) t
        (twoStores (put s flag (decide (hostOrdinal bags e = i)::s flag)) (emptyStore 58)) := by
  dsimp only
  obtain ⟨a,ha,p,A,h⟩ := pairHostFramed_runs s table u v bags e.1 e.2 M
    (hostOrdinal_bound bags e) raw x y fit
  let q : Store (d+46) := twoStores s p
  obtain ⟨b,hb,B⟩ := comparePulled_runs q (pairHostBank d) (firstBanks d 44 goal)
    (hostOrdinal bags e) i h ((twoStores_left ..).trans read)
  let S : Store (d+60) := @twoStores (d+46) 12 q (equalityStore (hostOrdinal bags e) i [decide (hostOrdinal bags e = i)])
  let U := rightStore (d:=d) (k:=58) S
  have initial : twoStores (twoStores s (emptyStore 44)) (emptyStore 12) =
      twoStores s (emptyStore 58) := by
    funext j
    have older (h : j.val < d+2) : j.val < d+46+2 := by omega
    simp only [twoStores]
    by_cases low : j.val < d+2
    · simp only [low,older low,dif_pos]
    · by_cases top : j.val < d+46+2 <;> simp [top,low,emptyStore]
  have split : S = twoStores s U := by
    apply split_right
    intro j
    change S (firstBanks (d+46) 12 (firstBanks d 44 j)) = s j
    simp only [S,q,twoStores_left]
  have ht : U 55 = [] := by
    change S (nextBanks (d+46) 12 9) = []
    rw [show S (nextBanks (d+46) 12 9) = _ from twoStores_right ..]
    rfl
  have hz : U 58 = [decide (hostOrdinal bags e = i)] := by
    change S (nextBanks (d+46) 12 12) = _
    rw [show S (nextBanks (d+46) 12 12) = _ from twoStores_right ..]
    rfl
  have AB := Block.seq_run (lift_first_run (emptyStore 12) A) B
  change ((liftBlock (firstBanks (d+46) 12) (pairHostAfter table u v)).seq
    (comparePulled (pairHostBank d) (firstBanks d 44 goal))).Run
    (@twoStores (d+46) 12 (twoStores s (emptyStore 44)) (emptyStore 12)) (a+b) S at AB
  rw [initial,split] at AB
  let K := pairHostCost bags e.1 e.2 M+10*(bags.length+i)+39
  have le : a+b ≤ K := by have hi := hostOrdinal_bound bags e; dsimp only [K]; omega
  have cap : boundedStore U K := fun j => (right_growth AB j).trans le
  obtain ⟨c,hc,C⟩ := extractScratch_runs 58 55 flag (by decide) s U ht K cap
  rw [hz,List.singleton_append] at C
  exact ⟨a+b+c,by omega,Block.seq_run AB C⟩

open private WidthPaper.ReductionComplete.Normalize.readEdgeHeader
  WidthPaper.ReductionComplete.Normalize.readEdgeHeader_runs from ScheduleEdgeTest

private def readPositiveEnd (dst : Bank 12) (d0 : (0 : Bank 12) ≠ dst)
    (d2 : (2 : Bank 12) ≠ dst) : Block 12 :=
  (changeOne 0 .pop).seq (readTagAt 0 2 dst (by decide) d0 d2)

private theorem readPositiveEnd_runs (dst : Bank 12) (d0 : (0 : Bank 12) ≠ dst)
    (d2 : (2 : Bank 12) ≠ dst) (s : Store 12) (n : Nat) (tail : Word)
    (input : s 0 = numericLiteralWire (n,true)++tail) (empty : s dst = []) :
    (readPositiveEnd dst d0 d2).Run s (2*n+4) (put (put s 0 tail) dst (marks n)) := by
  let q := put s 0 (ordinalField n++tail)
  have A := changeOne_run (0 : Bank 12) .pop s
  change s 0 = true::(ordinalField n++tail) at input
  rw [input] at A
  have ev : q dst = [] := (put_other _ d0.symm _).trans empty
  have B := readTagAt_runs (0 : Bank 12) 2 dst (by decide) d0 d2 q (marks n) tail rfl
  rw [ev,marks_len,marks_rev,List.append_nil,show put q 0 tail = put s 0 tail from put_again ..] at B
  exact (show 2+(2*n+2) = 2*n+4 by omega) ▸ Block.seq_run A B

/-- Parse the exact two positive endpoints of a real row, preserving its suffix. -/
def readPositivePair : Block 12 :=
  WidthPaper.ReductionComplete.Normalize.readEdgeHeader.seq
    ((readPositiveEnd 3 (by decide) (by decide)).seq (readPositiveEnd 4 (by decide) (by decide)))

theorem readPositivePair_runs (s : Store 12) (e : EdgeIds) (tail : Word)
    (src : s 0 = numericRowWire (positiveRow e.1 e.2)++tail) (a0 : s 3 = []) (b0 : s 4 = []) :
    readPositivePair.Run s (2*(e.1+e.2)+12)
      (put (put (put s 0 tail) 3 (marks e.1)) 4 (marks e.2)) := by
  let w := numericLiteralWire (e.1,true)++(numericLiteralWire (e.2,true)++tail)
  let v := numericLiteralWire (e.2,true)++tail
  let q := put s 0 w
  let r := put (put q 0 v) 3 (marks e.1)
  have A := WidthPaper.ReductionComplete.Normalize.readEdgeHeader_runs s w (by
    simp only [src,numericRowWire,positiveRow,List.length_cons,List.length_nil,List.flatMap_cons,
      List.flatMap_nil,List.append_nil,List.append_assoc,w])
  have a : q 3 = [] := a0
  have b : r 4 = [] := b0
  have B := readPositiveEnd_runs 3 (by decide) (by decide) q e.1 v rfl a
  have C := readPositiveEnd_runs 4 (by decide) (by decide) r e.2 tail (by
    rw [show r 0 = v from (put_other _ (by decide : (0 : Bank 12) ≠ 3) _).trans (put_here ..)]) b
  have fmt : put (put r 0 tail) 4 (marks e.2) =
      put (put (put s 0 tail) 3 (marks e.1)) 4 (marks e.2) := by
    dsimp only [r,q]
    rw [put_commute _ 3 0 _ _ (by decide),put_again,put_again]
  rw [fmt] at C
  exact (show 4+((2*e.1+4)+(2*e.2+4)) = 2*(e.1+e.2)+12 by omega) ▸
    Block.seq_run A (Block.seq_run B C)

/-- Emit the two positive endpoints held in the actual machine registers. -/
def writePositivePair : Block 12 := writeTruthRows [[(0,true),(1,true)]]

theorem writePositivePair_runs (s : Store 12) (e : EdgeIds) (M : Nat)
    (x : s 3 = marks e.1) (y : s 4 = marks e.2) (z : s 5 = []) (a : s 7 = []) (b : s 9 = [])
    (fits : e.1 ≤ M ∧ e.2 ≤ M) :
    ∃ t ≤ 24*M+26, writePositivePair.Run s t
      (put s 8 ((numericRowWire (positiveRow e.1 e.2)).reverse++s 8)) := by
  let regs : Fin 3 → Nat := ![e.1,e.2,0]
  have values : ∀ j : Fin 3, s (![3,4,5] j) = marks (regs j) := by
    intro j
    fin_cases j <;> assumption
  have cap : ∀ j : Fin 3, regs j ≤ M := by
    intro j
    fin_cases j
    · exact fits.1
    · exact fits.2
    · exact Nat.zero_le _
  obtain ⟨t,ht,A⟩ := writeTruthRows_runs [[(0,true),(1,true)]] regs s values a b M cap
    (fun r h => by rcases List.mem_singleton.mp h with rfl; decide)
  change t ≤ _ at ht
  have eq : numericCNFWire
      ([[(0,true),(1,true)]].map (List.map fun (j,b) => (regs j,b))) =
      numericRowWire (positiveRow e.1 e.2) := by
    change numericRowWire (positiveRow e.1 e.2)++[] = _
    exact List.append_nil _
  rw [eq] at A
  exact ⟨t,by simpa only [List.length_singleton,Nat.mul_one,Nat.add_assoc] using ht,A⟩

#print axioms pairHostTest_runs
#print axioms readPositivePair_runs
#print axioms writePositivePair_runs

end WidthPaper.ReductionComplete.Normalize

