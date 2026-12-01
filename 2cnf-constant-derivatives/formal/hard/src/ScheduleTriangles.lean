import ScheduleTruthRows

set_option autoImplicit false

namespace WidthPaper.ReductionComplete.Normalize

open ReadTwo FinalHard.Blocks StackWire

private def triangleRows : TruthRows :=
  [[(0,true),(1,true)],[(0,true),(2,true)],[(1,true),(2,true)]]

def numericTriangle (n : Nat) : Emitter.RawCNF :=
  [[(3*n,true),(3*n+1,true)],[(3*n,true),(3*n+2,true)],[(3*n+1,true),(3*n+2,true)]]

def numericTriangles : Nat → Nat → Emitter.RawCNF
  | 0, _ => []
  | k+1, n => numericTriangle n ++ numericTriangles k (n+1)

def triangleStore (k n : Nat) (out : Word) : Store 12 :=
  fun j => if j = 0 then marks k else if j = 3 then marks (3*n)
    else if j = 4 then marks (3*n+1) else if j = 5 then marks (3*n+2)
    else if j = 8 then out else []

private def incBy (j : Bank 12) : Nat → Block 12
  | 0 => Block.skip
  | i+1 => (changeOne j (.push true)).seq (incBy j i)

private theorem incBy_runs (j : Bank 12) (k n : Nat) (q : Store 12)
    (h : q j = marks n) :
    (incBy j k).Run q (2*k+1) (put q j (marks (n+k))) := by
  induction k generalizing q n with
  | zero => simpa only [incBy,Nat.mul_zero,Nat.zero_add,Nat.add_zero,← h,put_same] using Block.skip_run q
  | succ k ih =>
    let z := put q j (marks (n+1))
    have a := changeOne_run j (.push true) q
    rw [h] at a
    have b : (changeOne j (.push true)).Run q 2 z := by simpa only [StackOp.apply,marks_cons] using a
    have c := Block.seq_run b (ih (n+1) z (put_here ..))
    have n' : n+1+k = n+(k+1) := by omega
    have t : 2+(2*k+1) = 2*(k+1)+1 := by omega
    simpa only [incBy,t,n',z,put_again] using c

def triangleStep : Block 12 :=
  (writeTruthRows triangleRows).seq
    ((changeOne 0 .pop).seq ((incBy 3 3).seq ((incBy 4 3).seq (incBy 5 3))))

theorem triangleStep_runs (k n : Nat) (out : Word) :
    ∃ t ≤ 72*(3*n+2)+105, triangleStep.Run (triangleStore (k+1) n out) t
      (triangleStore k (n+1) ((numericCNFWire (numericTriangle n)).reverse++out)) := by
  let s := triangleStore (k+1) n out
  let reg := (![3*n,3*n+1,3*n+2] : Fin 3 → Nat)
  let new := (numericCNFWire (numericTriangle n)).reverse++out
  let a := put s 8 new
  let b := put a 0 (marks k)
  let c := put b 3 (marks (3*n+3))
  let d := put c 4 (marks (3*n+1+3))
  have cap (i : Fin 3) : reg i ≤ 3*n+2 := by
    fin_cases i <;> simp [reg,Matrix.cons_val_zero]
  obtain ⟨u,hu,write⟩ := writeTruthRows_runs triangleRows reg s
    (by intro i; fin_cases i <;> rfl) rfl rfl (3*n+2) cap (by decide)
  have p : (writeTruthRows triangleRows).Run s u a := write
  have q := changeOne_run (0 : Bank 12) .pop a
  have q' : (changeOne 0 .pop).Run a 2 b := q
  have r := incBy_runs 3 3 (3*n) b rfl
  have t := incBy_runs 4 3 (3*n+1) c rfl
  have v := incBy_runs 5 3 (3*n+2) d rfl
  have out' : put d 5 (marks (3*n+2+3)) = triangleStore k (n+1) new := by
    funext j
    fin_cases j <;> rfl
  rw [out'] at v
  change u ≤ (24*(3*n+2)+25)*3+1 at hu
  exact ⟨u+23,by omega,Block.seq_run p (Block.seq_run q' (Block.seq_run r (Block.seq_run t v)))⟩

/-- Write the three internal edges of each numeric triangle to bank 8, in
ordinal order, using only bit-stack operations. -/
def emitTriangles : Block 12 := Block.loop (nonempty 0) triangleStep

theorem emitTriangles_runs (k n M : Nat) (out : Word) (size : n+k ≤ M) :
    ∃ t ≤ (216*M+250)*k+1, emitTriangles.Run (triangleStore k n out) t
      (triangleStore 0 (n+k) ((numericCNFWire (numericTriangles k n)).reverse++out)) := by
  induction k generalizing n out with
  | zero => simpa only [Nat.mul_zero,Nat.zero_add,Nat.add_zero,numericTriangles,numericCNFWire,
      List.flatMap_nil,List.reverse_nil,List.nil_append] using
        (show ∃ t ≤ 1, emitTriangles.Run (triangleStore 0 n out) t (triangleStore 0 n out)
          from ⟨1,le_rfl,Block.loop_done rfl⟩)
  | succ k ih =>
    obtain ⟨u,hu,a⟩ := triangleStep_runs k n out
    obtain ⟨v,hv,b⟩ := ih (n+1) ((numericCNFWire (numericTriangle n)).reverse++out) (by omega)
    have nz : nonempty 0 (tops (triangleStore (k+1) n out)) = true := rfl
    have all := Block.loop_step nz a b
    rw [show n+1+k = n+(k+1) by omega] at all
    refine ⟨u+v+1,?_,?_⟩
    · rw [Nat.mul_succ]
      omega
    · simpa only [emitTriangles,numericTriangles,numericCNFWire,List.flatMap_append,
        List.reverse_append,List.append_assoc] using all

#print axioms triangleStep_runs
#print axioms emitTriangles_runs

end WidthPaper.ReductionComplete.Normalize

