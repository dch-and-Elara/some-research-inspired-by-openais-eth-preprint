import ScheduleTriangleCount
import ScheduleTriangleExact

set_option autoImplicit false

namespace WidthPaper.ReductionComplete.Normalize

open ReadTwo FinalHard.Blocks StackWire

/-- The edge block reads a forward CNF and its unary wire count. It retains
cross edges and internal edges in two groups for later concatenation. -/
def triangleEdgeBlock : Block 26 :=
  let left := firstBanks 12 12
  let right := nextBanks 12 12
  (liftBlock left tripleLeft).seq
    ((liftBlock left emitCrossRows).seq
      ((move (left 4) (right 4)).seq (liftBlock right trianglesFromAnchor)))
where
  tripleLeft : Block 12 := (move 4 3).seq (tripleOrdinal.seq (move 3 4))

private theorem tripleLeft_runs (wire out : Word) (n : Nat) :
    triangleEdgeBlock.tripleLeft.Run (crossStore wire out n) (24*n+6) (crossStore wire out (3*n)) := by
  let a := crossStore wire out n
  let b := put (put a 4 []) 3 (marks n)
  let c := put b 3 (marks (3*n))
  have A := move_run (4 : Bank 12) 3 (by decide) a
  simp only [show a 4 = marks n from rfl,show a 3 = [] from rfl,marks_rev,marks_len,List.append_nil] at A
  have B := tripleOrdinal_runs b n rfl rfl rfl rfl
  have C := move_run (3 : Bank 12) 4 (by decide) c
  simp only [show c 3 = marks (3*n) from rfl,show c 4 = [] from rfl,marks_rev,marks_len,List.append_nil] at C
  have exit : put (put c 3 []) 4 (marks (3*n)) = crossStore wire out (3*n) := by
    funext j
    fin_cases j <;> rfl
  rw [exit] at C
  have all := Block.seq_run A (Block.seq_run B C)
  rw [show 3*n+1+(12*n+4+(3*(3*n)+1)) = 24*n+6 by omega] at all
  exact all

def triangleCrossWire (w : Nat) (F : Emitter.RawCNF) : Word :=
  (numericCNFWire (numericCrossRows F (3*w))).reverse

def triangleInternalWire (w : Nat) (F : Emitter.RawCNF) : Word :=
  (numericCNFWire (numericTriangles (w+F.length) 0)).reverse

def triangleEdgeBudget (M : Nat) : Nat :=
  24*M+6+((366*M+249)*M+1)+(3*M+1)+((216*M+259)*M+8)

theorem triangleEdgeBlock_runs (w : Nat) (F : Emitter.RawCNF) (M : Nat)
    (total : 3*(w+F.length) ≤ M)
    (short : ∀ row ∈ F, row.length ≤ 3)
    (inside : ∀ row ∈ F, ∀ p ∈ row, p.1 ≤ M) :
    ∃ t ≤ triangleEdgeBudget M,
      triangleEdgeBlock.Run (twoStores (crossStore (numericCNFWire F) [] w) (fun _ : Bank 12 => [])) t
        (twoStores (crossStore [] (triangleCrossWire w F) 0)
          (triangleStore 0 (w+F.length) (triangleInternalWire w F))) := by
  let b : Store 12 := fun _ => []
  let k := w+F.length
  let s := crossStore (numericCNFWire F) [] w
  let z := crossStore [] (triangleCrossWire w F) (3*k)
  let l := firstBanks 12 12
  let r := nextBanks 12 12
  have A := lift_first_run b (tripleLeft_runs (numericCNFWire F) [] w)
  obtain ⟨u,hu,B⟩ := emitCrossRows_runs F [] (3*w) M (by omega) short inside
  have add : 3*w+3*F.length = 3*k := by dsimp [k]; omega
  simp only [List.append_nil,add] at B
  have B' := lift_first_run b B
  have C := move_run (l 4) (r 4) (bank_groups_disjoint _ _).symm (twoStores z b)
  dsimp only [l,r] at C
  simp only [twoStores_left,twoStores_right,twoStores_put_first,twoStores_put_next,
    show z 4 = marks (3*k) from rfl,show b 4 = [] from rfl,marks_rev,marks_len,List.append_nil] at C
  have fmt₁ : put z 4 [] = crossStore [] (triangleCrossWire w F) 0 := by
    funext j
    fin_cases j <;> rfl
  have fmt₂ : put b 4 (marks (3*k)) = triangleCountStore k 0 := by
    funext j
    fin_cases j <;> rfl
  rw [fmt₁,fmt₂] at C
  obtain ⟨v,hv,D⟩ := trianglesFromAnchor_runs k
  have D' := lift_next_run (crossStore [] (triangleCrossWire w F) 0) D
  have all := Block.seq_run A (Block.seq_run B' (Block.seq_run C D'))
  have size : k ≤ M := by omega
  have rowCount : F.length ≤ M := by omega
  have timeU := Nat.mul_le_mul_left (366*M+249) rowCount
  have timeV := Nat.mul_le_mul (show 216*k+259 ≤ 216*M+259 by omega) size
  refine ⟨_,?_,all⟩
  unfold triangleEdgeBudget
  omega

#print axioms triangleEdgeBlock_runs

end WidthPaper.ReductionComplete.Normalize


