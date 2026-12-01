import ScheduleTruthRows

set_option autoImplicit false

namespace WidthPaper.ReductionComplete.Normalize

open ReadTwo CNFCompiler FinalHard.Blocks StackWire

private def truthDispatch (same : Bool) (tag : Word) : Block 12 :=
  Block.test (nonempty 13)
    ((changeOne 13 .pop).seq (writeTruthRows (truthRows (tag++[false]) same)))
    (writeTruthRows (truthRows tag same))

private def truthSelect (flags : Word) : Block 12 :=
  branchFlags 13 2 (truthDispatch (flags == [false,false]))

def emitGateTruthRows : Block 12 :=
  (compareUnaryAt 3 4 (by decide) (by decide) (by decide)).seq
    ((compareUnaryAt 4 3 (by decide) (by decide) (by decide)).seq (branchFlags 12 2 truthSelect))

private theorem rowsShort (rs : TruthRows) (h : rs.all (fun row => decide (row.length ≤ 3)) = true) :
    ∀ row ∈ rs, row.length ≤ 3 := by
  simpa using List.all_eq_true.mp h

private theorem truthRows_size (g : Gate Nat) (same : Bool) :
    (truthRows (gateReadTag g) same).length ≤ 4 ∧
      ∀ row ∈ truthRows (gateReadTag g) same, row.length ≤ 3 := by
  have len : (truthRows (gateReadTag g) same).length ≤ 4 := by
    cases g <;> cases same <;> simp [gateReadTag,truthRows]
  have sml : (truthRows (gateReadTag g) same).all (fun row => decide (row.length ≤ 3)) = true := by
    cases g <;> cases same <;> simp [gateReadTag,truthRows]
  exact ⟨len,rowsShort _ sml⟩

private theorem chooseTruth_runs (g : Gate Nat) (same : Bool)
    (q : Store 12) (reg : Fin 3 → Nat) {M : Nat} (fit : ∀ j, reg j ≤ M)
    (tag : q 13 = gateReadTag g)
    (values : ∀ j : Fin 3, q (![3,4,5] j) = marks (reg j))
    (t₇ : q 7 = []) (t₉ : q 9 = []) :
    ∃ t ≤ 96*M+110, (branchFlags 13 2 (truthDispatch same)).Run q t
      (put (put q 13 []) 8
        ((numericCNFWire (((truthRows (gateReadTag g) same)).map
          (List.map fun (j,b) => (reg j,b)))).reverse++q 8)) := by
  let base := put q 13 []
  let rs := truthRows (gateReadTag g) same
  obtain ⟨count,size⟩ := truthRows_size g same
  have passes (j : Fin 3) : base (![3,4,5] j) = marks (reg j) := by fin_cases j <;> exact values _
  obtain ⟨u,hu,tail⟩ := writeTruthRows_runs rs reg base passes t₇ t₉ M fit size
  have umax : u ≤ 96*M+101 := by
    have h := Nat.mul_le_mul_left (24*M+25) count
    change u ≤ (24*M+25)*(truthRows (gateReadTag g) same).length+1 at hu
    omega
  have out : base 8 = q 8 := rfl
  rw [out] at tail
  cases g with
  | const v =>
    let mid := put q 13 [false]
    have pop : (changeOne 13 .pop).Run mid 2 base := by
      have p := changeOne_run (13 : Bank 12) .pop mid
      simpa only [mid,base,StackOp.apply,put_here,List.tail_cons,put_again] using p
    have active : nonempty 13 (tops mid) = true := rfl
    have r := Block.test_yes (no:=writeTruthRows (truthRows [v,false] same)) active (Block.seq_run pop tail)
    have exe : (truthDispatch same [v,false]).Run mid (2+u+1)
        (put base 8 ((numericCNFWire (rs.map (List.map fun (j,b) => (reg j,b)))).reverse++q 8)) := r
    have read := branchFlags_runs 13 [v,false] [false] q _ tag (truthDispatch same) _ exe
    exact ⟨6+(2+u+1),by omega,read⟩
  | not a =>
    have no : nonempty 13 (tops base) = false := rfl
    have exe := Block.test_no (yes := (changeOne 13 .pop).seq
      (writeTruthRows (truthRows ([true,false]++[false]) same))) no tail
    have read := branchFlags_runs 13 [true,false] [] q _ (by simpa only [List.append_nil] using tag)
      (truthDispatch same) _ exe
    exact ⟨6+(u+1),by omega,read⟩
  | and a b =>
    have no : nonempty 13 (tops base) = false := rfl
    have exe := Block.test_no (yes := (changeOne 13 .pop).seq
      (writeTruthRows (truthRows ([false,true]++[false]) same))) no tail
    have read := branchFlags_runs 13 [false,true] [] q _ (by simpa only [List.append_nil] using tag)
      (truthDispatch same) _ exe
    exact ⟨6+(u+1),by omega,read⟩
  | xor a b =>
    have no : nonempty 13 (tops base) = false := rfl
    have exe := Block.test_no (yes := (changeOne 13 .pop).seq
      (writeTruthRows (truthRows ([true,true]++[false]) same))) no tail
    have read := branchFlags_runs 13 [true,true] [] q _ (by simpa only [List.append_nil] using tag)
      (truthDispatch same) _ exe
    exact ⟨6+(u+1),by omega,read⟩

theorem emitGateTruthRows_runs (g : Gate Nat) (out : Nat) (q : Store 12) (M : Nat)
    (fit : gateOperandA g ≤ M ∧ gateOperandB g ≤ M ∧ out ≤ M)
    (args : q 3 = marks (gateOperandA g) ∧ q 4 = marks (gateOperandB g) ∧ q 5 = marks out)
    (tag : q 13 = gateReadTag g) (scratch : q 7 = [] ∧ q 9 = [] ∧ q 10 = [] ∧ q 11 = [] ∧ q 12 = []) :
    ∃ t ≤ 100*M+142, emitGateTruthRows.Run q t
      (put (put q 13 []) 8 ((numericCNFWire (truthRowsNumeric g out)).reverse++q 8)) := by
  let a := gateOperandA g
  let b := gateOperandB g
  let m := put q 12 [decide (a < b)]
  let flags : Word := [decide (b < a),decide (a < b)]
  let z := put m 12 flags
  obtain ⟨u,hu,first⟩ := compareUnaryAt_runs 3 4 (by decide) (by decide) (by decide)
    q a b args.1 args.2.1 scratch.2.2.1 scratch.2.2.2.1
  rw [scratch.2.2.2.2] at first
  obtain ⟨v,hv,second⟩ := compareUnaryAt_runs 4 3 (by decide) (by decide) (by decide)
    m b a args.2.1 args.1 scratch.2.2.1 scratch.2.2.2.1
  have restore : put z 12 [] = q := by
    change put (put (put q 12 _) 12 _) 12 [] = q
    rw [put_again,put_again,← scratch.2.2.2.2,put_same]
  have same : (flags == [false,false]) = (a == b) := by
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq,flags,List.cons.injEq,decide_eq_false_iff_not,and_true]
    omega
  let reg : Fin 3 → Nat := ![a,b,out]
  have regFit (j : Fin 3) : reg j ≤ M := by
    fin_cases j
    · exact fit.1
    · exact fit.2.1
    · exact fit.2.2
  have known (j : Fin 3) : q (![3,4,5] j) = marks (reg j) := by
    fin_cases j
    · exact args.1
    · exact args.2.1
    · exact args.2.2
  obtain ⟨w,hw,tail⟩ := chooseTruth_runs g (a == b) q reg regFit tag known scratch.1 scratch.2.1
  have branch : (truthSelect flags).Run (put z 12 []) w
      (put (put q 13 []) 8 ((numericCNFWire (truthRowsNumeric g out)).reverse++q 8)) := by
    rw [restore]
    unfold truthSelect
    rw [same]
    exact tail
  have final := branchFlags_runs 12 flags [] z _ (by rw [List.append_nil]; rfl) truthSelect w branch
  have ha := (min_le_left a b).trans fit.1
  have hb := (min_le_left b a).trans fit.2.1
  exact ⟨u+(v+(6+w)),by omega,Block.seq_run first (Block.seq_run second final)⟩

#print axioms emitGateTruthRows_runs

end WidthPaper.ReductionComplete.Normalize
