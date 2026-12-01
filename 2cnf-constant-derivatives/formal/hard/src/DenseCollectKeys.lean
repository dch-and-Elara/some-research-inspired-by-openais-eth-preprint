import DenseClauseClassify
import DenseNormalizeWrite


set_option autoImplicit false

namespace WidthPaper.ReductionComplete.Normalize

open FinalHard.Blocks ReadTwo

def recordKey {n : Nat} (l : Literal n) : Word :=
  StackLookup.field (StackHeader.payload l.index.val)

def selected {n : Nat} (c : List (Literal n)) : Word :=
  if CNFTrace.tautological c then [] else c.flatMap recordKey

def emitSlot (i : Fin 3) : Block 12 :=
  emitKeyAt (idBank i) 13 2
    (by fin_cases i <;> decide) (by fin_cases i <;> decide) (by decide)

theorem emitSlot_runs {n : Nat} (i : Fin 3) (l : Literal n) (s : Store 12)
    (h : s (idBank i) = StackHeader.payload l.index.val) :
    (emitSlot i).Run s (2*(StackHeader.payload l.index.val).length+2)
      (put (put s (idBank i) []) 13 ((recordKey l).reverse++s 13)) := by
  have r := emitKeyAt_runs (idBank i) 13 2
    (by fin_cases i <;> decide) (by fin_cases i <;> decide) (by decide) s
  rw [h] at r
  exact r

def emitSmall : Block 12 := Block.test low (emitSlot 0) Block.skip

def emitLarge : Block 12 := (emitSlot 0).seq ((emitSlot 1).seq
  (Block.test low (emitSlot 2) Block.skip))

def emitClauseKeys : Block 12 := Block.test high
  ((changeOne 13 .pop).seq emitLarge) ((changeOne 13 .pop).seq emitSmall)

/-- All clause scratch banks are drained between iterations. Source
suffix and output accumulator are kept on their own banks. -/
def scratch : List (Bank 12) := [1,2,3,4,5,6,7,8,9,10,11,12]

def clearSlots (ids : List (Bank 12)) : Block 12 :=
  ids.foldr (fun i r => (clear i).seq r) Block.skip

def clearState (s : Store 12) (ids : List (Bank 12)) : Store 12 :=
  fun j => if j ∈ ids then [] else s j

theorem clearSlots_runs (ids : List (Bank 12)) (s : Store 12) :
    ∃ t ≤ 3*(ids.map fun i => (s i).length).sum+ids.length+1,
      (clearSlots ids).Run s t (clearState s ids) := by
  induction ids generalizing s with
  | nil =>
    exact ⟨1,by simp,by simpa [clearSlots,clearState] using Block.skip_run s⟩
  | cons i rest ih =>
    let mid := put s i []
    obtain ⟨t,ht,h⟩ := ih mid
    have move := clear_run i s
    have eq : clearState mid rest = clearState s (i::rest) := by
      funext j
      by_cases b : j ∈ rest <;> by_cases e : j = i <;> simp [clearState,mid,put,b,e]
    rw [eq] at h
    have fit (rows : List (Bank 12)) : (rows.map fun j => (mid j).length).sum ≤
        (rows.map fun j => (s j).length).sum := by
      induction rows with
      | nil => simp
      | cons j rest rec =>
        have one : (mid j).length ≤ (s j).length := by
          by_cases eq : j = i <;> simp [mid,put,eq]
        simp only [List.map_cons,List.sum_cons]
        exact Nat.add_le_add one rec
    refine ⟨3*(s i).length+1+t,?_,Block.seq_run move h⟩
    simp only [List.map_cons,List.sum_cons,List.length_cons]
    have bound := fit rest
    omega

def collectClause : Block 12 :=
  classifyClause.seq
    ((Block.test (fun v => v 1 == some true) (changeOne 13 .pop) emitClauseKeys).seq (clearSlots scratch))

def collect : Block 12 := Block.loop (nonempty 0) collectClause

#print axioms emitSlot_runs
#print axioms clearSlots_runs

end WidthPaper.ReductionComplete.Normalize

