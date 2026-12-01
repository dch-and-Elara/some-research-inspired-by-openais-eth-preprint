import DenseNormalizeClause
import DenseRankSourceMachine

set_option autoImplicit false

namespace WidthPaper.ReductionComplete.Normalize

open FinalHard.Blocks ReadTwo StackWire

abbrev RankedLiteral := Bool × Nat

def rankedLitWord (l : RankedLiteral) : Word := signedRankField l.1 l.2

def rankedClauseWord (c : List RankedLiteral) : Word :=
  DenseInput.arityBits c.length ++ c.flatMap rankedLitWord

def rankFilled (s : Store 12) (i : Fin 3) (l : RankedLiteral) (tail : Word) : Store 12 :=
  put (put (put s 0 tail) (signBank i) (l.1::s (signBank i)))
    (idBank i) (marks l.2 ++ s (idBank i))

theorem readRankedLiteral_runs (s : Store 12) (i : Fin 3) (l : RankedLiteral) (tail : Word)
    (src : s 0 = rankedLitWord l ++ tail) (scratch : s 7 = []) :
    (readOne i).Run s (5*(marks l.2).length+5)
      (rankFilled s i l tail) := by
  exact loadLiteralAt_runs _ _ (by fin_cases i <;> decide) (by fin_cases i <;> decide)
    (by fin_cases i <;> decide) (by fin_cases i <;> decide) (by fin_cases i <;> decide)
    s l.1 _ tail src scratch

/-- Reference state of a fully loaded clause. Calling readClause leaves
the original input suffix and the arity bits as well as all three slots. -/
def rankLoaded (s : Store 12) (c : List (RankedLiteral)) (tail : Word) : Store 12 :=
  let h := afterHeader s c.length (c.flatMap rankedLitWord ++ tail)
  match c with
  | [] => h
  | a::rest =>
    let f := rankFilled h 0 a (rest.flatMap rankedLitWord ++ tail)
    match rest with
    | [] => f
    | b::more =>
      let f := rankFilled f 1 b (more.flatMap rankedLitWord ++ tail)
      match more with
      | [] => f
      | d::_ => rankFilled f 2 d tail

private theorem scratch_filled (s : Store 12) (i : Fin 3) (l : RankedLiteral) (tail : Word) :
    rankFilled s i l tail 7 = s 7 := by fin_cases i <;> rfl

private theorem low_filled (s : Store 12) (i : Fin 3) (l : RankedLiteral) (tail : Word) :
    tops (rankFilled s i l tail) 2 = tops s 2 := by fin_cases i <;> rfl

private theorem compare_len (c : List (RankedLiteral)) :
    2*(c.map (fun l => (marks l.2).length)).sum+c.length
      ≤ (c.flatMap rankedLitWord).length := by
  have tagged (bits : Word) : (StackLookup.field bits).length = 2*bits.length+1 := by
    induction bits with
    | nil => rfl
    | cons b bs ih => simp only [StackLookup.field,List.length_cons,ih]; omega
  induction c with
  | nil => simp
  | cons a cs ih =>
    simp only [List.map_cons,List.sum_cons,List.length_cons,List.flatMap_cons,List.length_append,
      rankedLitWord,signedRankField,tagged] at *
    omega

private theorem payload_bound (c : List (RankedLiteral)) :
    5*(c.map (fun l => (marks l.2).length)).sum+5*c.length+7 ≤
      5*(rankedClauseWord c).length+7 := by
  have h := compare_len c
  simp only [rankedClauseWord,DenseInput.arityBits,List.length_append,List.length_cons,List.length_nil]
  omega

private abbrev rankArity : Block 12 :=
  liftBlock (three 0 2 13 (by decide) (by decide) (by decide)) arityHeader

theorem readRankedClause_runs (s : Store 12) (c : List (RankedLiteral)) (bound : c.length ≤ 3)
    (tail : Word) (src : s 0 = rankedClauseWord c ++ tail) (scratch : s 7 = []) :
    ∃ t ≤ 5*(rankedClauseWord c).length+7,
      readClause.Run s t (rankLoaded s c tail) := by
  have cost := payload_bound c
  have h := readArity_runs s c.length (c.flatMap rankedLitWord ++ tail)
    (by simpa only [rankedClauseWord,List.append_assoc] using src)
  rcases c with _ | ⟨a,_ | ⟨b,_ | ⟨d,_ | ⟨e,rest⟩⟩⟩⟩
  · let m := afterHeader s 0 tail
    have k : (Block.test low (readOne 0) Block.skip).Run m 2 m :=
      Block.test_no (cond:=low) (yes:=readOne 0) rfl (Block.skip_run _)
    have out := Block.test_no (cond:=high) (yes:=(readOne 0).seq
      ((readOne 1).seq (Block.test low (readOne 2) Block.skip))) rfl k
    exact ⟨7,by omega,Block.seq_run h out⟩
  · let m := afterHeader s 1 (rankedLitWord a ++ tail)
    have k := readRankedLiteral_runs m 0 a tail rfl scratch
    have out := Block.test_no (cond:=high) (yes:=(readOne 0).seq
      ((readOne 1).seq (Block.test low (readOne 2) Block.skip))) rfl
      (Block.test_yes (cond:=low) (no:=Block.skip) rfl k)
    have hc : 4+(5*(marks a.2).length+5+1+1) ≤ 5*(rankedClauseWord [a]).length+7 := by
      simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,List.length_cons,List.length_nil] at cost
      omega
    refine ⟨_,hc,?_⟩
    have h' : rankArity.Run s 4 m := by
      simpa only [m,List.flatMap_cons,List.flatMap_nil,List.append_nil] using h
    simpa only [readClause,rankLoaded,List.flatMap_cons,List.flatMap_nil,List.append_nil,m] using Block.seq_run h' out
  · let m := afterHeader s 2 (rankedLitWord a ++ rankedLitWord b ++ tail)
    let fa := rankFilled m 0 a (rankedLitWord b ++ tail)
    let fb := rankFilled fa 1 b tail
    have A := readRankedLiteral_runs m 0 a (rankedLitWord b ++ tail)
      (by simp [m,afterHeader,put,List.append_assoc]) scratch
    have B := readRankedLiteral_runs fa 1 b tail rfl scratch
    have K : (Block.test low (readOne 2) Block.skip).Run fb 2 fb :=
      Block.test_no (cond:=low) (yes:=readOne 2) rfl (Block.skip_run _)
    have out := Block.test_yes (cond:=high) (no:=Block.test low (readOne 0) Block.skip) rfl
       (Block.seq_run A (Block.seq_run B K))
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,List.length_cons,List.length_nil] at cost
    have h' : rankArity.Run s 4 m := by
      simpa only [m,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.append_assoc] using h
    have run := Block.seq_run h' out
    let l (x : RankedLiteral) := (marks x.2).length
    refine ⟨4+(5*l a+5+(5*l b+5+2)+1),by dsimp [l]; omega,?_⟩
    simpa only [l,readClause,rankLoaded,m,fa,fb,List.flatMap_cons,List.flatMap_nil,
      List.append_nil,List.append_assoc] using run
  · let m := afterHeader s 3
      (rankedLitWord a ++ rankedLitWord b ++ rankedLitWord d ++ tail)
    let fa := rankFilled m 0 a (rankedLitWord b ++ (rankedLitWord d ++ tail))
    let fb := rankFilled fa 1 b (rankedLitWord d ++ tail)
    have A := readRankedLiteral_runs m 0 a (rankedLitWord b ++ (rankedLitWord d ++ tail))
      (by simp [m,afterHeader,put,List.append_assoc]) scratch
    have B := readRankedLiteral_runs fa 1 b (rankedLitWord d ++ tail)
      rfl scratch
    have D := readRankedLiteral_runs fb 2 d tail rfl scratch
    have out := Block.test_yes (cond:=high) (no:=Block.test low (readOne 0) Block.skip) rfl
      (Block.seq_run A (Block.seq_run B (Block.test_yes (cond:=low) (no:=Block.skip) rfl D)))
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,List.length_cons,List.length_nil] at cost
    have h' : rankArity.Run s 4 m := by
      simpa only [m,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.append_assoc] using h
    have run := Block.seq_run h' out
    let l (x : RankedLiteral) := (marks x.2).length
    refine ⟨4+(5*l a+5+(5*l b+5+(5*l d+5+1))+1),by dsimp [l]; omega,?_⟩
    simpa only [l,readClause,rankLoaded,m,fa,fb,List.flatMap_cons,List.flatMap_nil,
      List.append_nil,List.append_assoc] using run
  · simp at bound

#print axioms readRankedLiteral_runs
#print axioms readRankedClause_runs

theorem rankSource_repr (s : SAT3) :
    s.clauses.flatMap (chosenDenseClause s) =
      (s.clauses.filter fun c => !CNFTrace.tautological c).flatMap (fun c =>
        rankedClauseWord (c.map fun l => (l.sign,(Emitter.usedIDs (CanonicalTrace.prune s)).idxOf l.index))) := by
  generalize s.clauses = cs
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    cases h : CNFTrace.tautological c with
    | false =>
      simp [chosenDenseClause,h,rankedClauseWord,denseClauseRecord,rankedLitWord,List.flatMap_map,ih]
      rfl
    | true => simp [chosenDenseClause,h,ih]

#print axioms rankSource_repr

end WidthPaper.ReductionComplete.Normalize



