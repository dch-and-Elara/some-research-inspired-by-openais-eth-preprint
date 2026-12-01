import SignedHostVector
import HostedInput

set_option autoImplicit false

namespace WidthPaper.ReductionComplete.Normalize

open FinalHard.Blocks StackWire ReadTwo

/-- Index of the first common true bit, or the length of the shorter
tape if none are common. -/
def firstCommon : Word → Word → Nat
  | x::xs, y::ys => if x && y then 0 else firstCommon xs ys+1
  | _, _ => 0

def commonStore (xs ys : Word) (acc : Nat) : Store 12 :=
  fun j => if j=0 then xs else if j=1 then ys else if j=3 then marks acc else []

private def seek (v : Tops 12) : Bool :=
  nonempty 0 v && nonempty 1 v && !(v 0 == some true && v 1 == some true)

private def advance (i : Bank 12) : StackOp :=
  if i=0 ∨ i=1 then .pop else if i=3 then .push true else .keep

private def seekStep : Block 12 := Block.atom (fun _ => advance)

private theorem seekStep_runs (x y : Bool) (xs ys : Word) (a : Nat) :
    seekStep.Run (commonStore (x::xs) (y::ys) a) 2 (commonStore xs ys (a+1)) := by
  have A := Block.atom_run (fun _ => advance) (commonStore (x::xs) (y::ys) a)
  have fmt : update advance (commonStore (x::xs) (y::ys) a) = commonStore xs ys (a+1) := by
    funext i
    fin_cases i <;> rfl
  rw [fmt] at A
  exact A

def commonHostBlock : Block 12 := Block.loop seek seekStep

/-- The two tapes are actually scanned in lockstep until their first
common bag. Both unread suffixes are preserved. -/
theorem commonHostBlock_runs (xs ys : Word) (a : Nat) :
    let p := firstCommon xs ys
    commonHostBlock.Run (commonStore xs ys a) (3*p+1)
      (commonStore (xs.drop p) (ys.drop p) (a+p)) := by
  induction xs generalizing ys a with
  | nil =>
    cases ys with
    | nil => exact Block.loop_done rfl
    | cons y ys => exact Block.loop_done rfl
  | cons x xs ih =>
    cases ys with
    | nil => exact Block.loop_done rfl
    | cons y ys =>
      by_cases hit : (x && y) = true
      · have stop : seek (tops (commonStore (x::xs) (y::ys) a)) = false := by
          have hx : x = true := (Bool.and_eq_true_iff.mp hit).1
          have hy : y = true := (Bool.and_eq_true_iff.mp hit).2
          subst x
          subst y
          rfl
        simpa only [firstCommon,hit,if_true,Nat.mul_zero,Nat.zero_add,List.drop_zero,Nat.add_zero]
          using (show commonHostBlock.Run (commonStore (x::xs) (y::ys) a) 1
            (commonStore (x::xs) (y::ys) a) from Block.loop_done stop)
      · have go : seek (tops (commonStore (x::xs) (y::ys) a)) = true := by
          cases x <;> cases y <;> first | rfl | contradiction
        have run := Block.loop_step go (seekStep_runs x y xs ys a) (ih ys (a+1))
        simp only [firstCommon,if_neg hit,List.drop_succ_cons]
        have times : 2+(3*firstCommon xs ys+1)+1 = 3*(firstCommon xs ys+1)+1 := by omega
        have n : a+1+firstCommon xs ys = a+(firstCommon xs ys+1) := by omega
        rw [times,n] at run
        exact run

theorem firstCommon_at (xs ys : Word) (j : Nat)
    (hit : xs[j]? = some true ∧ ys[j]? = some true)
    (early : ∀ i < j, ¬ (xs[i]? = some true ∧ ys[i]? = some true)) :
    firstCommon xs ys = j := by
  induction j generalizing xs ys with
  | zero =>
    cases xs <;> cases ys <;> simp only [List.getElem?_nil,List.getElem?_cons_zero,Option.some.injEq,
      reduceCtorEq,false_and,and_false] at hit
    obtain ⟨rfl,rfl⟩ := hit
    rfl
  | succ j ih =>
    cases xs with
    | nil => simp at hit
    | cons x xs =>
      cases ys with
      | nil => simp at hit
      | cons y ys =>
        have miss : ¬ ((x && y) = true) := by
          intro yes
          obtain ⟨rfl,rfl⟩ := Bool.and_eq_true_iff.mp yes
          exact early 0 (Nat.zero_lt_succ j) ⟨rfl,rfl⟩
        have next : xs[j]? = some true ∧ ys[j]? = some true := by
          simpa only [List.getElem?_cons_succ] using hit
        have before (i : Nat) (lt : i < j) :
            ¬ (xs[i]? = some true ∧ ys[i]? = some true) := by
          simpa only [List.getElem?_cons_succ] using early (i+1) (Nat.succ_lt_succ lt)
        rw [firstCommon,if_neg miss,ih _ _ next before]

open SignedLift

/-- The host prescribed by the checked signed lift is exactly the first
index a simultaneous scan of endpoint-membership vectors must find. -/
theorem exactEarliestHost {N T : Nat} (es : List (Fin N × Fin N))
    (bags : Fin T → Finset (Fin N))
    (cover : TwoCNFWidth.Covers (fun u v => (u,v) ∈ es) bags)
    (loopless : ∀ e ∈ es, e.1 ≠ e.2)
    (i : Fin (ordered es bags cover).length) :
    let e := (ordered es bags cover)[i]
    let H := hostsFromOldBags es bags cover loopless
    let bits (v : Fin N) : Word := List.ofFn (fun t : Fin T => decide (v ∈ bags t))
    firstCommon (bits e.1) (bits e.2) = (H.host i).val := by
  dsimp only
  let H := hostsFromOldBags es bags cover loopless
  let h := H.host i
  let e := (ordered es bags cover)[i]
  let bits (v : Fin N) : Word := List.ofFn (fun t : Fin T => decide (v ∈ bags t))
  have mem (k : Fin T) (v : Fin N) : (bits v)[k.val]? = some true ↔ v ∈ bags k := by
    have lt : k.val < (bits v).length := by
      rw [show (bits v).length = T by simp [bits]]
      exact k.isLt
    rw [List.getElem?_eq_getElem lt]
    simp [bits]
  have inLeft : e.1 ∈ bags h := by
    rw [← computed_old_bag es bags cover loopless h]
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,H.left i⟩
  have inRight : e.2 ∈ bags h := by
    rw [← computed_old_bag es bags cover loopless h]
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,H.right i⟩
  apply firstCommon_at _ _ h.val ⟨(mem h _).mpr inLeft,(mem h _).mpr inRight⟩
  intro j hj facts
  let k : Fin T := ⟨j,hj.trans h.isLt⟩
  have L := (mem k _).mp facts.1
  have R := (mem k _).mp facts.2
  rw [← computed_old_bag es bags cover loopless k] at L R
  have le : h ≤ k := by
    change max (H.first e.1) (H.first e.2) ≤ k
    exact max_le (Finset.mem_filter.mp L).2.1 (Finset.mem_filter.mp R).2.1
  exact (Nat.not_le_of_lt hj) le

#print axioms commonHostBlock_runs
#print axioms exactEarliestHost

end WidthPaper.ReductionComplete.Normalize
