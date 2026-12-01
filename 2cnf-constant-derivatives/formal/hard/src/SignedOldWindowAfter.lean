import SignedOldWindow

set_option autoImplicit false

namespace WidthPaper.ReductionComplete.Normalize

open FinalHard.Blocks StackWire ReadTwo SignedLift

open private WidthPaper.ReductionComplete.Normalize.vectorAfter
  WidthPaper.ReductionComplete.Normalize.vectorAfter_runs
  WidthPaper.ReductionComplete.Normalize.vectorTape_read
  WidthPaper.ReductionComplete.Normalize.numericVector_eq from SignedHostAfter
open private WidthPaper.ReductionComplete.Normalize.WindowExact.congr from SignedOldWindow

theorem hitOrdinals_membership (xs : Word) (i q : Nat) :
    q ∈ hitOrdinals i xs ↔ ∃ j : Nat, xs[j]? = some true ∧ q=i+j := by
  induction xs generalizing i q with
  | nil => simp [hitOrdinals]
  | cons b bs ih =>
    constructor
    · intro h
      cases hB : b
      · have t : q ∈ hitOrdinals (i+1) bs := by simpa [hitOrdinals,hB] using h
        obtain ⟨j,ht,eq⟩ := (ih (i+1) q).mp t
        exact ⟨j+1,by simpa only [List.getElem?_cons_succ] using ht,by omega⟩
      · have t : q=i ∨ q ∈ hitOrdinals (i+1) bs := by simpa [hitOrdinals,hB] using h
        rcases t with hsame | tail
        · exact ⟨0,by simp,by simpa using hsame⟩
        · obtain ⟨j,ht,eq⟩ := (ih (i+1) q).mp tail
          exact ⟨j+1,by simpa only [List.getElem?_cons_succ] using ht,by omega⟩
    · rintro ⟨j,h,qeq⟩
      cases j with
      | zero =>
        have ht : b=true := by simpa only [List.getElem?_cons_zero,Option.some.injEq] using h
        simp [hitOrdinals,ht,qeq]
      | succ j =>
        have t : q ∈ hitOrdinals (i+1) bs := (ih (i+1) q).mpr
          ⟨j,by simpa only [List.getElem?_cons_succ] using h,by omega⟩
        cases b
        · simpa [hitOrdinals] using t
        · simp [hitOrdinals,t]

theorem scanWindow_initial (xs : Word) :
    WindowExact (fun k => xs[k]? = some true) (scanWindow none 0 xs) := by
  have A := scanWindow_exact xs 0 none (fun _ => False)
    (WindowExact.empty (fun _ => not_false)) (by intro _ h; contradiction)
  apply WidthPaper.ReductionComplete.Normalize.WindowExact.congr A
  intro k
  simp only [false_or,hitOrdinals_membership,Nat.zero_add]
  constructor
  · rintro ⟨j,ok,rfl⟩
    exact ok
  · intro hk
    exact ⟨k,hk,rfl⟩

theorem scanWindow_old_exact (old : PathInstance) (path : old.ValidPath) (unit : old.UnitFree)
    (v : Fin old.n) :
    let H := hostsFromOldBags (oldEdges old) (oldBagsOf old) (oldBagsOf_cover old path)
      (oldEdges_loopless old unit)
    scanWindow none 0 ((numericBags old).map fun b => decide (v.val ∈ b)) =
      some ((H.first v).val,(H.last v).val) := by
  dsimp only
  let H := hostsFromOldBags (oldEdges old) (oldBagsOf old) (oldBagsOf_cover old path)
    (oldEdges_loopless old unit)
  let xs := (numericBags old).map fun b => decide (v.val ∈ b)
  have defx : xs = List.ofFn (fun t : Fin old.bags.length => decide (v ∈ oldBagsOf old t)) :=
    WidthPaper.ReductionComplete.Normalize.numericVector_eq old v
  have memWindow (q : Fin old.bags.length) :
      xs[q.val]? = some true ↔ (H.first v).val ≤ q.val ∧ q.val ≤ (H.last v).val := by
    rw [defx,List.getElem?_eq_getElem (by simpa only [List.length_ofFn] using q.isLt)]
    simp only [List.getElem_ofFn,Option.some.injEq,decide_eq_true_eq]
    rw [← computed_old_bag (oldEdges old) (oldBagsOf old) (oldBagsOf_cover old path)
      (oldEdges_loopless old unit) q]
    simp only [oldActive,Finset.mem_filter,Finset.mem_univ,true_and]
    rfl
  have f := (memWindow (H.first v)).mpr ⟨le_rfl,H.valid v⟩
  have l := (memWindow (H.last v)).mpr ⟨H.valid v,le_rfl⟩
  have every (k : Nat) (h : xs[k]? = some true) : (H.first v).val ≤ k ∧ k ≤ (H.last v).val := by
    have inside : k < xs.length := by
      by_contra! hn
      rw [List.getElem?_eq_none hn] at h
      contradiction
    have k' : k < old.bags.length := by simpa only [defx,List.length_ofFn] using inside
    exact (memWindow ⟨k,k'⟩).mp h
  have G := scanWindow_initial xs
  cases h : scanWindow none 0 xs with
  | none =>
    rw [h] at G
    exact (by cases G with | empty neg => exact (neg _ f).elim)
  | some row =>
    rcases row with ⟨a,b⟩
    rw [h] at G
    cases G with
    | some a b aa bb bounds =>
      have e : a = (H.first v).val := le_antisymm (bounds _ f).1 (every _ aa).1
      have q : b = (H.last v).val := le_antisymm (every _ bb).2 (bounds _ l).2
      exact congrArg some (Prod.ext e q)

def windowStage {d : Nat} (src : Bank d) : Block (d+14) :=
  (pullBackward src (0 : Bank 12) 2 9).seq (liftBlock (nextBanks d 12) windowScan)

private theorem windowStage_runs {d : Nat} (s : Store d) (src : Bank d) (xs : Word)
    (h : s src = xs.reverse) :
    ∃ t ≤ 9*xs.length+3+(15*xs.length+15)*xs.length+1,
      (windowStage src).Run (twoStores s (emptyStore 12)) t
        (twoStores s (windowRegs [] xs.length (scanWindow none 0 xs))) := by
  have A := pullBackward_runs src (0 : Bank 12) 2 9 (by decide) (by decide)
    s (emptyStore 12) rfl rfl
  have eq : put (emptyStore 12) 0 xs = windowRegs xs 0 none := by
    funext j; fin_cases j <;> rfl
  rw [h,List.length_reverse,List.reverse_reverse,show emptyStore 12 0=[] from rfl,List.append_nil,eq] at A
  obtain ⟨u,hu,R⟩ := windowScan_runs xs 0 xs.length none (by simp) (by
    exact ⟨Nat.zero_le _,Nat.zero_le _⟩)
  rw [Nat.zero_add] at R
  exact ⟨9*xs.length+3+u,by omega,Block.seq_run A (lift_next_run s R)⟩

def oldWindowAfter {d : Nat} (bags vertex : Bank d) : Block (d+30) :=
  (liftBlock (firstBanks (d+16) 12) (WidthPaper.ReductionComplete.Normalize.vectorAfter bags vertex)).seq
    (windowStage (vectorTape d))

def oldWindowRead (d : Nat) (right : Bool) : Bank (d+30) :=
  nextBanks (d+16) 12 (if right then 5 else 4)

def oldWindowCost (bags : List (List Nat)) (v M : Nat) : Nat :=
  vectorCost bags v M+9*bags.length+3+(15*bags.length+15)*bags.length+1

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2100000 in
/-- Obtain the exact first and last old bag positions from the same
physical path tape, not guessed abstraction bounds or preloaded events. -/
theorem oldWindowAfter_runs {d : Nat} (s : Store d) (bags vertex : Bank d)
    (old : PathInstance) (path : old.ValidPath) (unit : old.UnitFree) (v : Fin old.n)
    (rt : s bags = (bagTable (numericBags old)).reverse) (rv : s vertex = marks v.val) :
    let H := hostsFromOldBags (oldEdges old) (oldBagsOf old) (oldBagsOf_cover old path)
      (oldEdges_loopless old unit)
    ∃ t ≤ oldWindowCost (numericBags old) v.val old.n, ∃ q : Store (d+30),
      (oldWindowAfter bags vertex).Run
        (@twoStores (d+16) 12 (twoStores s (emptyStore 14)) (emptyStore 12)) t q ∧
      q (oldWindowRead d false) = marks (H.first v).val ∧
      q (oldWindowRead d true) = marks (H.last v).val := by
  dsimp only
  let bs := numericBags old
  let xs := bs.map fun b => decide (v.val ∈ b)
  let p := hostVectorStore [] v.val xs.reverse
  let q : Store (d+16) := twoStores s p
  obtain ⟨u,hu,A⟩ := WidthPaper.ReductionComplete.Normalize.vectorAfter_runs s bags vertex bs
    v.val old.n rt rv (numericBags_fit old old.n le_rfl)
  have bits : q (vectorTape d) = xs.reverse :=
    (@twoStores_right d 14 s p (nextBanks 12 0 0)).trans
      (WidthPaper.ReductionComplete.Normalize.vectorTape_read v.val xs.reverse)
  obtain ⟨m,hm,R⟩ := windowStage_runs q (vectorTape d) xs bits
  have on := scanWindow_old_exact old path unit v
  change scanWindow none 0 xs = _ at on
  rw [on] at R
  have lt : xs.length = bs.length := List.length_map _
  rw [lt] at hm
  refine ⟨u+m,?_,_,Block.seq_run (lift_first_run (emptyStore 12) A) R,?_,?_⟩
  · change u+m ≤ vectorCost bs v.val old.n+9*bs.length+3+(15*bs.length+15)*bs.length+1
    omega
  · exact (twoStores_right ..).trans rfl
  · exact (twoStores_right ..).trans rfl

#print axioms scanWindow_old_exact
#print axioms oldWindowAfter_runs

end WidthPaper.ReductionComplete.Normalize

