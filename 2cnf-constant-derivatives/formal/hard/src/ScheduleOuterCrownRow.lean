import ScheduleTruthRows
import CrownLoops

set_option autoImplicit false

namespace WidthPaper.ReductionComplete.Normalize

open ReadTwo FinalHard.Blocks StackWire FinalTail

def outerRowStore (n atVertex outer mate : Nat) (out : Word) : Store 12 :=
  fun j => if j = 0 then marks n else if j = 3 then marks atVertex else if j = 4 then marks outer
    else if j = 5 then marks mate else if j = 8 then out else []

private def pairRow : TruthRows := [[(0,true),(1,true)]]
private def outerPair (j k : Nat) : List (Nat × Bool) := [(j,true),(k,true)]
private def outerWrite (flags : Word) : Block 12 :=
  if flags == [false,false] then Block.skip else writeTruthRows pairRow

def outerRowStep : Block 12 :=
  (compareUnaryAt 3 5 (by decide) (by decide) (by decide)).seq
    ((compareUnaryAt 5 3 (by decide) (by decide) (by decide)).seq
      ((branchFlags 12 2 outerWrite).seq ((changeOne 0 .pop).seq (changeOne 3 (.push true)))))

private def addOuterPair (j k mate : Nat) (out : Word) : Word :=
  if j = mate then out else (numericRowWire (outerPair j k)).reverse++out

theorem outerRowStep_runs (n j k mate : Nat) (out : Word) (M : Nat)
    (bounds : j ≤ M ∧ k ≤ M ∧ mate ≤ M) :
    ∃ t ≤ 28*M+65, outerRowStep.Run (outerRowStore (n+1) j k mate out) t
      (outerRowStore n (j+1) k mate (addOuterPair j k mate out)) := by
  let q := outerRowStore (n+1) j k mate out
  let a := put q 12 [decide (j < mate)]
  let flags : Word := [decide (mate < j),decide (j < mate)]
  let b := put q 12 flags
  let out' := addOuterPair j k mate out
  let c := put q 8 out'
  let d := put c 0 (marks n)
  obtain ⟨x,hx,A⟩ := compareUnaryAt_runs 3 5 (by decide) (by decide) (by decide) q j mate
    rfl rfl rfl rfl
  obtain ⟨y,hy,B⟩ := compareUnaryAt_runs 5 3 (by decide) (by decide) (by decide) a mate j
    rfl rfl rfl rfl
  have B' : (compareUnaryAt 5 3 (by decide) (by decide) (by decide)).Run a y b := by
    simpa only [a,b,flags,put_here,put_again] using B
  have test : (flags == [false,false]) = (j == mate) := by
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq,flags,List.cons.injEq,decide_eq_false_iff_not,and_true]
    omega
  have inside : ∃ t ≤ 24*M+26, (outerWrite flags).Run q t c := by
    by_cases h : j = mate
    · have eq : c = q := by
        change put q 8 out' = q
        rw [show out' = out from if_pos h,← show q 8 = out from rfl]
        exact put_same ..
      have both : (flags == [false,false]) = true := by rw [test]; simp [h]
      exact ⟨1,by omega,by simpa only [outerWrite,both,if_true,eq] using Block.skip_run q⟩
    · let reg := (![j,k,mate] : Fin 3 → Nat)
      have cap (i : Fin 3) : reg i ≤ M := by
        fin_cases i
        exacts [bounds.1,bounds.2.1,bounds.2.2]
      obtain ⟨u,hu,emit⟩ := writeTruthRows_runs pairRow reg q (by intro i; fin_cases i <;> rfl)
        rfl rfl M cap (by decide)
      have both : (flags == [false,false]) = false := by rw [test]; simp [h]
      have run : (writeTruthRows pairRow).Run q u c := by
        simpa only [pairRow,reg,List.map_cons,List.map_nil,numericCNFWire,List.flatMap_cons,List.flatMap_nil,
          List.append_nil,c,out',addOuterPair,if_neg h,outerPair,show q 8 = out from rfl] using emit
      exact ⟨u,by change u ≤ (24*M+25)*1+1 at hu; omega,by simpa only [outerWrite,both,if_false] using run⟩
  obtain ⟨u,hu,C⟩ := inside
  have back : put b 12 [] = q := by
    change put (put q 12 _) 12 [] = q
    rw [put_again,← show q 12 = [] from rfl,put_same]
  have D := branchFlags_runs 12 flags [] b c (by simp only [b,put_here,List.append_nil])
    outerWrite u (by simpa only [back] using C)
  have E : (changeOne 0 .pop).Run c 2 d := changeOne_run ..
  have F : (changeOne 3 (.push true)).Run d 2 (outerRowStore n (j+1) k mate out') := by
    have go := changeOne_run (3 : Bank 12) (.push true) d
    have h : put d 3 (StackOp.apply (.push true) (d 3)) = outerRowStore n (j+1) k mate out' := by
      funext i
      fin_cases i <;> rfl
    rwa [h] at go
  have all := Block.seq_run A (Block.seq_run B' (Block.seq_run D (Block.seq_run E F)))
  have fLen : flags.length = 2 := rfl
  refine ⟨_,?_,all⟩
  rw [fLen]
  have L := bounds.1
  have R := bounds.2.2
  omega

def outerRowEdges : Nat → Nat → Nat → Nat → Emitter.RawCNF
  | 0, _, _, _ => []
  | n+1,j,k,mate => (if j = mate then [] else [outerPair j k])++outerRowEdges n (j+1) k mate

def outerRowBlock : Block 12 := Block.loop (nonempty 0) outerRowStep

theorem outerRowBlock_runs (n j k mate : Nat) (out : Word) (M : Nat)
    (h : j+n ≤ M ∧ k ≤ M ∧ mate ≤ M) :
    ∃ t ≤ (28*M+66)*n+1, outerRowBlock.Run (outerRowStore n j k mate out) t
      (outerRowStore 0 (j+n) k mate ((numericCNFWire (outerRowEdges n j k mate)).reverse++out)) := by
  induction n generalizing j out with
  | zero => simpa only [Nat.mul_zero,Nat.zero_add,Nat.add_zero,outerRowEdges,numericCNFWire,
      List.flatMap_nil,List.reverse_nil,List.nil_append] using
      (show ∃ t ≤ 1, outerRowBlock.Run (outerRowStore 0 j k mate out) t (outerRowStore 0 j k mate out)
        from ⟨1,le_rfl,Block.loop_done rfl⟩)
  | succ n ih =>
    obtain ⟨u,hu,A⟩ := outerRowStep_runs n j k mate out M ⟨by have := h.1; omega,h.2⟩
    obtain ⟨v,hv,B⟩ := ih (j+1) (addOuterPair j k mate out) ⟨by have := h.1; omega,h.2⟩
    have ready : nonempty 0 (tops (outerRowStore (n+1) j k mate out)) = true := rfl
    have exec := Block.loop_step ready A B
    rw [show j+1+n = j+(n+1) by omega] at exec
    refine ⟨u+v+1,?_,?_⟩
    · rw [Nat.mul_succ]
      omega
    · by_cases eq : j = mate <;>
        simpa only [outerRowBlock,outerRowEdges,addOuterPair,eq,if_true,if_false,List.nil_append,
          numericCNFWire,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil,
          List.reverse_append,List.append_assoc] using exec

#print axioms outerRowStep_runs
#print axioms outerRowBlock_runs

end WidthPaper.ReductionComplete.Normalize

