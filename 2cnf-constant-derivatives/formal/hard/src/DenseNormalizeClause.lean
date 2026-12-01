import DenseNormalizeLiteral

set_option autoImplicit false

namespace WidthPaper.ReductionComplete.Normalize

open FinalHard.Blocks ReadTwo StackWire

def signBank (i : Fin 3) : Bank 12 := ![6,8,9] i
def idBank (i : Fin 3) : Bank 12 := ![3,4,5] i

/-- The three literal slots are fixed in the machine's transition table.
Sign, key and suffix are physically available for subsequent comparisons. -/
def readOne (i : Fin 3) : Block 12 := loadLiteralAt (signBank i) (idBank i)

def filled {n : Nat} (s : Store 12) (i : Fin 3) (l : Literal n) (tail : Word) : Store 12 :=
  put (put (put s 0 tail) (signBank i) (l.sign::s (signBank i)))
    (idBank i) (StackHeader.payload l.index.val ++ s (idBank i))

theorem readOne_runs {n : Nat} (s : Store 12) (i : Fin 3) (l : Literal n) (tail : Word)
    (src : s 0 = DenseInput.literalRecord l ++ tail) (scratch : s 7 = []) :
    (readOne i).Run s (5*(StackHeader.payload l.index.val).length+5)
      (filled s i l tail) := by
  exact loadLiteralAt_runs _ _ (by fin_cases i <;> decide) (by fin_cases i <;> decide)
    (by fin_cases i <;> decide) (by fin_cases i <;> decide) (by fin_cases i <;> decide)
    s l.sign _ tail src scratch

private def readArity : Block 12 :=
  liftBlock (three 0 2 13 (by decide) (by decide) (by decide)) arityHeader

def low (v : Tops 12) : Bool := v 2 == some true
def high (v : Tops 12) : Bool := v 13 == some true

def readClause : Block 12 := readArity.seq
  (Block.test high
    ((readOne 0).seq ((readOne 1).seq (Block.test low (readOne 2) Block.skip)))
    (Block.test low (readOne 0) Block.skip))

def afterHeader (s : Store 12) (c : Nat) (tail : Word) : Store 12 :=
  put (put (put s 0 tail) 2 ((c%2 == 1)::s 2)) 13 ((c/2 == 1)::s 13)

theorem readArity_runs (s : Store 12) (a : Nat) (tail : Word)
    (src : s 0 = DenseInput.arityBits a ++ tail) :
    readArity.Run s 4 (afterHeader s a tail) := by
  have h := liftRun (three 0 2 13 (by decide) (by decide) (by decide)) s
    (arityHeader_runs (a%2 == 1) (a/2 == 1) tail (s 2) (s 13))
  rw [on_three,on_three] at h
  change s 0 = (a%2 == 1)::(a/2 == 1)::tail at src
  rw [← src,put_same,put_same,put_same] at h
  exact h

/-- Reference state of a fully loaded clause. Calling readClause leaves
the original input suffix and the arity bits as well as all three slots. -/
def loadedClause {n : Nat} (s : Store 12) (c : List (Literal n)) (tail : Word) : Store 12 :=
  let h := afterHeader s c.length (c.flatMap DenseInput.literalRecord ++ tail)
  match c with
  | [] => h
  | a::rest =>
    let f := filled h 0 a (rest.flatMap DenseInput.literalRecord ++ tail)
    match rest with
    | [] => f
    | b::more =>
      let f := filled f 1 b (more.flatMap DenseInput.literalRecord ++ tail)
      match more with
      | [] => f
      | d::_ => filled f 2 d tail

private theorem scratch_filled {n : Nat} (s : Store 12) (i : Fin 3) (l : Literal n) (tail : Word) :
    filled s i l tail 7 = s 7 := by fin_cases i <;> rfl

private theorem low_filled {n : Nat} (s : Store 12) (i : Fin 3) (l : Literal n) (tail : Word) :
    tops (filled s i l tail) 2 = tops s 2 := by fin_cases i <;> rfl

private theorem compare_len {n : Nat} (c : List (Literal n)) :
    2*(c.map (fun l => (StackHeader.payload l.index.val).length)).sum+c.length
      ≤ (c.flatMap DenseInput.literalRecord).length := by
  have tagged (bits : Word) : (StackLookup.field bits).length = 2*bits.length+1 := by
    induction bits with
    | nil => rfl
    | cons b bs ih => simp only [StackLookup.field,List.length_cons,ih]; omega
  induction c with
  | nil => simp
  | cons a cs ih =>
    simp only [List.map_cons,List.sum_cons,List.length_cons,List.flatMap_cons,List.length_append,
      DenseInput.literalRecord,tagged] at *
    omega

private theorem payload_bound {n : Nat} (c : List (Literal n)) :
    5*(c.map (fun l => (StackHeader.payload l.index.val).length)).sum+5*c.length+7 ≤
      5*(DenseInput.clauseRecord c).length+7 := by
  have h := compare_len c
  simp only [DenseInput.clauseRecord,DenseInput.arityBits,List.length_append,List.length_cons,List.length_nil]
  omega

theorem readClause_runs {n : Nat} (s : Store 12) (c : List (Literal n)) (bound : c.length ≤ 3)
    (tail : Word) (src : s 0 = DenseInput.clauseRecord c ++ tail) (scratch : s 7 = []) :
    ∃ t ≤ 5*(DenseInput.clauseRecord c).length+7,
      readClause.Run s t (loadedClause s c tail) := by
  have cost := payload_bound c
  have h := readArity_runs s c.length (c.flatMap DenseInput.literalRecord ++ tail)
    (by simpa only [DenseInput.clauseRecord,List.append_assoc] using src)
  rcases c with _ | ⟨a,_ | ⟨b,_ | ⟨d,_ | ⟨e,rest⟩⟩⟩⟩
  · let m := afterHeader s 0 tail
    have k : (Block.test low (readOne 0) Block.skip).Run m 2 m :=
      Block.test_no (cond:=low) (yes:=readOne 0) rfl (Block.skip_run _)
    have out := Block.test_no (cond:=high) (yes:=(readOne 0).seq
      ((readOne 1).seq (Block.test low (readOne 2) Block.skip))) rfl k
    exact ⟨7,by omega,Block.seq_run h out⟩
  · let m := afterHeader s 1 (DenseInput.literalRecord a ++ tail)
    have k := readOne_runs m 0 a tail rfl scratch
    have out := Block.test_no (cond:=high) (yes:=(readOne 0).seq
      ((readOne 1).seq (Block.test low (readOne 2) Block.skip))) rfl
      (Block.test_yes (cond:=low) (no:=Block.skip) rfl k)
    have hc : 4+(5*(StackHeader.payload a.index.val).length+5+1+1) ≤ 5*(DenseInput.clauseRecord [a]).length+7 := by
      simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,List.length_cons,List.length_nil] at cost
      omega
    refine ⟨_,hc,?_⟩
    have h' : readArity.Run s 4 m := by
      simpa only [m,List.flatMap_cons,List.flatMap_nil,List.append_nil] using h
    simpa only [readClause,loadedClause,List.flatMap_cons,List.flatMap_nil,List.append_nil,m] using Block.seq_run h' out
  · let m := afterHeader s 2 (DenseInput.literalRecord a ++ DenseInput.literalRecord b ++ tail)
    let fa := filled m 0 a (DenseInput.literalRecord b ++ tail)
    let fb := filled fa 1 b tail
    have A := readOne_runs m 0 a (DenseInput.literalRecord b ++ tail)
      (by simp [m,afterHeader,put,List.append_assoc]) scratch
    have B := readOne_runs fa 1 b tail rfl scratch
    have K : (Block.test low (readOne 2) Block.skip).Run fb 2 fb :=
      Block.test_no (cond:=low) (yes:=readOne 2) rfl (Block.skip_run _)
    have out := Block.test_yes (cond:=high) (no:=Block.test low (readOne 0) Block.skip) rfl
       (Block.seq_run A (Block.seq_run B K))
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,List.length_cons,List.length_nil] at cost
    have h' : readArity.Run s 4 m := by
      simpa only [m,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.append_assoc] using h
    have run := Block.seq_run h' out
    let l (x : Literal n) := (StackHeader.payload x.index.val).length
    refine ⟨4+(5*l a+5+(5*l b+5+2)+1),by dsimp [l]; omega,?_⟩
    simpa only [l,readClause,loadedClause,m,fa,fb,List.flatMap_cons,List.flatMap_nil,
      List.append_nil,List.append_assoc] using run
  · let m := afterHeader s 3
      (DenseInput.literalRecord a ++ DenseInput.literalRecord b ++ DenseInput.literalRecord d ++ tail)
    let fa := filled m 0 a (DenseInput.literalRecord b ++ (DenseInput.literalRecord d ++ tail))
    let fb := filled fa 1 b (DenseInput.literalRecord d ++ tail)
    have A := readOne_runs m 0 a (DenseInput.literalRecord b ++ (DenseInput.literalRecord d ++ tail))
      (by simp [m,afterHeader,put,List.append_assoc]) scratch
    have B := readOne_runs fa 1 b (DenseInput.literalRecord d ++ tail)
      rfl scratch
    have D := readOne_runs fb 2 d tail rfl scratch
    have out := Block.test_yes (cond:=high) (no:=Block.test low (readOne 0) Block.skip) rfl
      (Block.seq_run A (Block.seq_run B (Block.test_yes (cond:=low) (no:=Block.skip) rfl D)))
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,List.length_cons,List.length_nil] at cost
    have h' : readArity.Run s 4 m := by
      simpa only [m,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.append_assoc] using h
    have run := Block.seq_run h' out
    let l (x : Literal n) := (StackHeader.payload x.index.val).length
    refine ⟨4+(5*l a+5+(5*l b+5+(5*l d+5+1))+1),by dsimp [l]; omega,?_⟩
    simpa only [l,readClause,loadedClause,m,fa,fb,List.flatMap_cons,List.flatMap_nil,
      List.append_nil,List.append_assoc] using run
  · simp at bound

#print axioms readOne_runs
#print axioms readArity_runs
#print axioms readClause_runs

end WidthPaper.ReductionComplete.Normalize

