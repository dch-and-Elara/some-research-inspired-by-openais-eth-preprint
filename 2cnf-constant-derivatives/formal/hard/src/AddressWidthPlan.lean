import AddressDoubleUnary
import DenseUnaryOrder
import DenseSortedLoop
import Mathlib.Data.Nat.Log

set_option autoImplicit false

namespace WidthPaper.ReductionComplete.Normalize

open ReadTwo FinalHard.Blocks

def capacityStore (n e : Nat) (mark : Word) : Store 12 := fun j =>
  if j = 3 then marks (2^e)
  else if j = 4 then marks n
  else if j = 2 then marks e
  else if j = 12 then mark
  else []

private def testCapacity : Block 12 :=
  compareUnaryAt 3 4 (by decide) (by decide) (by decide)

private def needCapacity (v : Tops 12) : Bool := v 12 == some true

private def bumpCapacity : Block 12 :=
  (changeOne 12 .pop).seq (doubleCapacity.seq
    ((changeOne 2 (.push true)).seq testCapacity))

private def capacityLoop : Block 12 := Block.loop needCapacity bumpCapacity

private theorem testCapacity_runs (n e : Nat) :
    ∃ t ≤ 2*n+13,
      testCapacity.Run (capacityStore n e []) t
        (capacityStore n e [decide (2^e < n)]) := by
  obtain ⟨t,ht,h⟩ := compareUnaryAt_runs 3 4 (by decide) (by decide) (by decide)
    (capacityStore n e []) (2^e) n rfl rfl rfl rfl
  have fit := min_le_right (2^e) n
  have eq : put (capacityStore n e []) 12 (decide (2^e < n)::capacityStore n e [] 12) =
      capacityStore n e [decide (2^e < n)] := by
    funext j
    fin_cases j <;> rfl
  rw [eq] at h
  exact ⟨t,by omega,h⟩

private theorem bumpCapacity_runs (n e U : Nat) (bound : 2^e ≤ U) :
    ∃ t ≤ 9*U+2*n+20,
      bumpCapacity.Run (capacityStore n e [decide (2^e < n)]) t
        (capacityStore n (e+1) [decide (2^(e+1) < n)]) := by
  let s := capacityStore n e [decide (2^e < n)]
  let old := capacityStore n e []
  have a := changeOne_run (k:=12) 12 .pop s
  have ea : put s 12 (StackOp.apply .pop (s 12)) = old := by
    funext j
    fin_cases j <;> rfl
  rw [ea] at a
  have b := doubleCapacity_runs old (2^e) rfl rfl rfl
  let mid := put old 3 (marks (2*2^e))
  have c := changeOne_run (k:=12) 2 (.push true) mid
  have ec : put mid 2 (StackOp.apply (.push true) (mid 2)) = capacityStore n (e+1) [] := by
    funext j
    fin_cases j <;> first
    | rfl
    | change marks (2*2^e) = marks (2^(e+1))
      rw [pow_succ,Nat.mul_comm]
  rw [ec] at c
  obtain ⟨u,hu,d⟩ := testCapacity_runs n (e+1)
  exact ⟨2+(9*2^e+3+(2+u)),by omega,Block.seq_run a (Block.seq_run b (Block.seq_run c d))⟩

private theorem capacityLoop_runs (n K e U : Nat) (start : e ≤ K)
    (stop : n ≤ 2^K) (least : ∀ k < K, 2^k < n) (bound : 2^K ≤ U) :
    ∃ t ≤ (9*U+2*n+21)*(K-e)+1,
      capacityLoop.Run (capacityStore n e [decide (2^e < n)]) t (capacityStore n K [false]) := by
  let fuel := K-e
  have ef : e+fuel = K := by dsimp [fuel]; omega
  have general (f k : Nat) (eq : k+f = K) :
      ∃ t ≤ (9*U+2*n+21)*f+1,
      capacityLoop.Run (capacityStore n k [decide (2^k < n)]) t (capacityStore n K [false]) := by
    induction f generalizing k with
    | zero =>
      have same : k = K := by omega
      subst k
      have last : decide (2^K < n) = false := decide_eq_false (Nat.not_lt_of_ge stop)
      rw [last]
      exact ⟨1,by simp,Block.loop_done rfl⟩
    | succ f ih =>
      have lower : k < K := by omega
      have flag : decide (2^k < n) = true := decide_eq_true (least k lower)
      have cond : needCapacity (tops (capacityStore n k [decide (2^k < n)])) = true := by rw [flag]; rfl
      have lim : 2^k ≤ U :=
        (Nat.pow_le_pow_right (show 0<2 by decide) (show k ≤ K by omega)).trans bound
      obtain ⟨a,ha,first⟩ := bumpCapacity_runs n k U lim
      obtain ⟨b,hb,rest⟩ := ih (k+1) (by omega)
      refine ⟨a+b+1,?_,Block.loop_step cond first rest⟩
      simp only [Nat.mul_add,Nat.mul_one]
      omega
  exact general fuel e ef

/-- Given the ordinary unary number of distinct rows, supply the
least address width and the exact power-of-two capacity. -/
def planCapacity : Block 12 :=
  (move 0 4).seq ((changeOne 3 (.push true)).seq (testCapacity.seq capacityLoop))

def countInput (n : Nat) : Store 12 := fun j => if j = 0 then marks n else []

theorem planCapacity_runs (n : Nat) :
    let K := Nat.clog 2 n
    ∃ t ≤ (9*(2*n+1)+2*n+21)*K+5*n+17+2,
      planCapacity.Run (countInput n) t (capacityStore n K [false]) := by
  dsimp only
  let K := Nat.clog 2 n
  have stop : n ≤ 2^K := Nat.le_pow_clog (by decide) n
  have least (k : Nat) (hk : k < K) : 2^k < n := by
    by_contra neg
    have z := (Nat.clog_le_iff_le_pow (by decide : 1 < (2 : Nat))).mpr (Nat.le_of_not_gt neg)
    change K ≤ k at z
    omega
  have cap : 2^K ≤ 2*n+1 := by
    by_cases z : n = 0
    · subst n
      simp [K]
    · have lim : K ≤ Nat.log 2 n+1 :=
        (Nat.clog_le_iff_le_pow (by decide)).mpr (Nat.lt_pow_succ_log_self (by decide) n).le
      have lower := Nat.pow_log_le_self 2 z
      apply (Nat.pow_le_pow_right (by decide : 0 < (2 : Nat)) lim).trans
      rw [pow_succ]
      omega
  let m := put (put (countInput n) 0 []) 4 (marks n)
  have a := move_run (k:=12) 0 4 (by decide) (countInput n)
  have a' : (move (k:=12) 0 4).Run (countInput n) (3*n+1) m := by
    simpa only [m,show countInput n 0 = marks n from rfl,show countInput n 4 = [] from rfl,
      marks_len,marks_rev,List.append_nil] using a
  have b := changeOne_run (k:=12) 3 (.push true) m
  have eb : put m 3 (StackOp.apply (.push true) (m 3)) = capacityStore n 0 [] := by
    funext j
    fin_cases j <;> rfl
  rw [eb] at b
  obtain ⟨u,hu,c⟩ := testCapacity_runs n 0
  obtain ⟨v,hv,d⟩ := capacityLoop_runs n K 0 (2*n+1) (Nat.zero_le _) stop least cap
  refine ⟨3*n+1+(2+(u+v)),?_,Block.seq_run a' (Block.seq_run b (Block.seq_run c d))⟩
  rw [Nat.sub_zero] at hv
  change _ ≤ (9*(2*n+1)+2*n+21)*K+5*n+17+2
  omega

private def capacityOutput : Block 12 :=
  (emitKeyAt 2 13 7 (by decide) (by decide) (by decide)).seq
    ((emitKeyAt 3 13 7 (by decide) (by decide) (by decide)).seq (move 13 1))

def addressPlanWord (n : Nat) : Word :=
  StackLookup.field (marks (Nat.clog 2 n))++StackLookup.field (marks (2^Nat.clog 2 n))

def addressPlanProgram : Program := .primitive (planCapacity.seq capacityOutput).machine

def addressPlanCost (n : Nat) : Nat :=
  (9*(2*n+1)+2*n+21)*(n+1)+30*n+50

theorem addressPlanProgram_runs (n : Nat) :
    ∃ t ≤ addressPlanCost n, addressPlanProgram.Runs (marks n) t (addressPlanWord n) := by
  obtain ⟨u,hu,run⟩ := planCapacity_runs n
  let K := Nat.clog 2 n
  let P := 2^K
  let s := capacityStore n K [false]
  let a := StackLookup.field (marks K)
  let b := StackLookup.field (marks P)
  let m := put (put s 2 []) 13 a.reverse
  let q := put (put m 3 []) 13 (b.reverse++a.reverse)
  have first := emitKeyAt_runs (2 : Bank 12) 13 7 (by decide) (by decide) (by decide) s
  rw [show s 2 = marks K from rfl,show s 13 = [] from rfl,marks_len,List.append_nil] at first
  have second := emitKeyAt_runs (3 : Bank 12) 13 7 (by decide) (by decide) (by decide) m
  rw [show m 3 = marks P from rfl,show m 13 = a.reverse from put_here ..,marks_len] at second
  have third := move_run (k:=12) 13 1 (by decide) q
  rw [show q 13 = b.reverse++a.reverse from put_here ..,show q 1 = [] from rfl,
    List.reverse_append,List.reverse_reverse,List.reverse_reverse,List.append_nil,
    List.length_append,List.length_reverse,List.length_reverse,field_length,field_length,marks_len,marks_len] at third
  let full := planCapacity.seq capacityOutput
  have init : full.machine.initial (marks n) = ⟨full.entry,countInput n⟩ := by
    unfold Machine.initial
    apply congrArg (fun st : Store 12 => (⟨full.entry,st⟩ : Frame full.machine))
    funext j
    fin_cases j <;> rfl
  have all := Block.seq_run run (Block.seq_run first (Block.seq_run second third))
  have caps : K ≤ n+1 ∧ P ≤ 2*n+1 := by
    by_cases z : n = 0
    · subst n
      simp [K,P]
    · have w : K ≤ Nat.log 2 n+1 :=
        (Nat.clog_le_iff_le_pow (by decide)).mpr (Nat.lt_pow_succ_log_self (by decide) n).le
      have small : Nat.log 2 n ≤ n := Nat.log_le_self _ _
      have low := Nat.pow_log_le_self 2 z
      have high := Nat.pow_le_pow_right (show 0 < (2 : Nat) by decide) w
      rw [pow_succ] at high
      exact ⟨by omega,by change 2^K ≤ 2*n+1; omega⟩
  change K ≤ n+1 ∧ P ≤ 2*n+1 at caps
  have mult := Nat.mul_le_mul_left (9*(2*n+1)+2*n+21) caps.1
  refine ⟨u+(2*K+2+(2*P+2+(3*((2*P+1)+(2*K+1))+1))),?_,.primitive ?_⟩
  · unfold addressPlanCost
    change u ≤ (9*(2*n+1)+2*n+21)*K+5*n+17+2 at hu
    omega
  · change full.machine.Runs (full.machine.initial (marks n)) _ (a++b)
    rw [init]
    have outword : put (put q 13 []) (1 : Bank 12) (a++b) (1 : Bank 12) = a++b := put_here ..
    exact outword ▸ all.physical

#print axioms addressPlanProgram_runs

#print axioms planCapacity_runs

end WidthPaper.ReductionComplete.Normalize

