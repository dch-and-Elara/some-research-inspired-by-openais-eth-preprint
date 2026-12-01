import ScheduleEdgeLexAll
import SchedulePositiveEdgeSource

set_option autoImplicit false

namespace WidthPaper.ReductionComplete.Normalize

open ReadTwo FinalHard.Blocks StackWire

abbrev sortedOld (d : Nat) := firstBanks d 30
abbrev sortedNew (d : Nat) := nextBanks d 30

def loadLexFrame {d : Nat} (edges vertices : Bank d) : Block (d+32) :=
  let l := sortedOld d
  let r := sortedNew d
  (move (l edges) (r (lexMain (lexControl 1)))).seq
    ((copyForward (l vertices) (r (lexLimits 0)) (r (lexLimits 2))).seq
      (copyForward (l vertices) (r (lexLimits 1)) (r (lexLimits 2))))

theorem loadLexFrame_runs {d : Nat} (s : Store d) (edges vertices : Bank d)
    (apart : edges ≠ vertices) (wire : Word) (N : Nat)
    (ew : s edges = wire.reverse) (nv : s vertices = marks N) :
    (loadLexFrame edges vertices).Run (twoStores s (fun _ : Bank 30 => []))
      (3*wire.length+12*N+5) (twoStores (put s edges []) (edgeLexFrame wire N 0 0 0 0 N [])) := by
  let l := sortedOld d
  let r := sortedNew d
  let source := put s edges []
  let p := edgeLexFrame wire 0 0 0 0 0 0 []
  let q := edgeLexFrame wire N 0 0 0 0 0 []
  let z := edgeLexFrame wire N 0 0 0 0 N []
  let blank : Store 30 := fun _ => []
  have A := move_run (l edges) (r (lexMain (lexControl 1))) (bank_groups_disjoint _ _).symm (twoStores s blank)
  have A' : (move (l edges) (r (lexMain (lexControl 1)))).Run (twoStores s blank)
      (3*wire.length+1) (twoStores source p) := by
    have f : put blank (lexMain (lexControl 1)) wire = p := by
      unfold p edgeLexFrame
      have h : (fun _ : Bank 30 => []) =
          @twoStores 26 2 (@twoStores 12 12 (fun _ => []) (fun _ => [])) (fun _ => []) := by
        funext j
        simp only [twoStores]
        split <;> first | rfl | split <;> rfl
      rw [show blank = _ from h,twoStores_put_first,twoStores_put_first]
      have ctrl : put (fun _ : Bank 12 => []) 1 wire = edgeLexStore wire 0 0 0 0 [] := by
        funext j
        fin_cases j <;> rfl
      rw [ctrl]
      congr 1
      funext j
      fin_cases j <;> rfl
    simpa only [l,r,source,twoStores_left,twoStores_right,ew,List.length_reverse,List.reverse_reverse,
      show blank (lexMain (lexControl 1)) = [] from rfl,List.append_nil,twoStores_put_first,twoStores_put_next,f] using A
  have kept : source vertices = marks N := (put_other _ apart.symm _).trans nv
  have C (cur final : Store 30) (i : Bank 2) (h : i ≠ 2)
      (empty : cur (lexLimits 2) = []) (dest : cur (lexLimits i) = [])
      (f : put cur (lexLimits i) (marks N) = final) :
      (copyForward (l vertices) (r (lexLimits i)) (r (lexLimits 2))).Run
        (twoStores source cur) (6*N+2) (twoStores source final) := by
    have run := copyForward_runs (l vertices) (r (lexLimits i)) (r (lexLimits 2))
      (bank_groups_disjoint _ _) (bank_groups_disjoint _ _) (fun ne => h (lexLimits.injective (r.injective ne)))
      (twoStores source cur) ((twoStores_right ..).trans empty)
    simpa only [l,r,twoStores_left,twoStores_right,kept,marks_len,dest,List.append_nil,twoStores_put_next,f] using run
  have B := C p q 0 (by decide) rfl rfl (by
    unfold p
    rw [edgeLexFrame,twoStores_put_next]
    congr 1
    funext j
    fin_cases j <;> rfl)
  have D := C q z 1 (by decide) rfl rfl (by
    unfold q
    rw [edgeLexFrame,twoStores_put_next]
    congr 1
    funext j
    fin_cases j <;> rfl)
  rw [show 3*wire.length+12*N+5 = 3*wire.length+1+(6*N+2+(6*N+2)) by omega]
  exact Block.seq_run A' (Block.seq_run B D)

theorem positiveRowsWire_count (es : List EdgeIds) : es.length ≤ (positiveRowsWire es).length := by
  induction es with
  | nil => exact Nat.zero_le _
  | cons p es ih =>
    rw [positiveRow_cons,List.length_cons,List.length_append]
    have h : 1 ≤ (numericRowWire (positiveRow p.1 p.2)).length := by
      simp [numericRowWire,positiveRow,DenseInput.arityBits]
    omega

def sortedExtraBudget (M : Nat) : Nat := 15*M+5+(edgeLexPerRow M M M+1)*M+1

theorem sortedExtraBudget_poly {f : Nat → Nat} (h : StepPolynomial f) :
    StepPolynomial (fun L => sortedExtraBudget (f L)) := by
  let c := StepPolynomial.constant
  let mul {g : Nat → Nat} (n : Nat) (hp : StepPolynomial g) := (c n).mul hp
  let perPair := (((mul 6 h).add (mul 35 h)).add ((((mul 24 h).add (c 101)).mul h))).add (c 45)
  let perRow := (((perPair.add (c 1)).mul h).add (mul 9 h)).add (c 8)
  exact (((mul 15 h).add (c 5)).add ((perRow.add (c 1)).mul h)).add (c 1)

theorem edgeLexPerRow_mono {N bytes rows M : Nat} (a : N ≤ M) (b : bytes ≤ M) (c : rows ≤ M) :
    edgeLexPerRow N bytes rows ≤ edgeLexPerRow M M M := by
  have prod := Nat.mul_le_mul (Nat.add_le_add_right (Nat.mul_le_mul_left 24 a) 101) c
  have core : edgeLexCost N bytes rows ≤ edgeLexCost M M M := by
    unfold edgeLexCost
    have x := Nat.mul_le_mul_left 6 b
    have y := Nat.mul_le_mul_left 35 a
    omega
  unfold edgeLexPerRow
  have x := Nat.mul_le_mul (Nat.add_le_add_right core 1) a
  have y := Nat.mul_le_mul_left 9 a
  omega

theorem sortLoadedEdges_runs {d : Nat} (s : Store d) (edges vertices : Bank d)
    (apart : edges ≠ vertices) (es : List EdgeIds) (N M : Nat)
    (ew : s edges = (positiveRowsWire es).reverse) (nv : s vertices = marks N)
    (ncap : N ≤ M) (wcap : (positiveRowsWire es).length ≤ M)
    (bounded : ∀ e ∈ es, e.1 ≤ N ∧ e.2 ≤ N) :
    let sorted := lexEdges es 0 N N
    ∃ t ≤ sortedExtraBudget M,
      ((loadLexFrame edges vertices).seq (liftBlock (sortedNew d) edgeLexAll)).Run
        (twoStores s (fun _ : Bank 30 => [])) t
        (twoStores (put s edges []) (edgeLexFrame (positiveRowsWire es) 0 0 N 0 sorted.length N
          (edgeFields sorted).reverse)) := by
  dsimp only
  let wire := positiveRowsWire es
  have A := loadLexFrame_runs s edges vertices apart wire N ew nv
  obtain ⟨u,hu,B⟩ := edgeLexAll_runs es N 0 N 0 [] bounded (by omega)
  simp only [Nat.zero_add,List.append_nil] at B
  have cap := edgeLexPerRow_mono ncap wcap ((positiveRowsWire_count es).trans wcap)
  have ub := hu.trans (Nat.add_le_add_right (Nat.mul_le_mul (Nat.add_le_add_right cap 1) ncap) 1)
  refine ⟨3*wire.length+12*N+5+u,?_,Block.seq_run A (lift_next_run (put s edges []) B)⟩
  change wire.length ≤ M at wcap
  unfold sortedExtraBudget
  omega

#print axioms loadLexFrame_runs
#print axioms sortedExtraBudget_poly
#print axioms sortLoadedEdges_runs

end WidthPaper.ReductionComplete.Normalize

