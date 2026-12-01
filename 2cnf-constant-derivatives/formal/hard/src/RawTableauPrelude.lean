import StackArithmetic
import VerifierTableauWord
import TotalVerifier
import Mathlib.Tactic.FinCases

/-! A fixed primitive-stack preprocessor for the ordinary uniform tableau.
It starts with only x.  Its output encodes the exact witness width in unary,
a delimiter, and the immutable input prefix of the verifier (not the witness). -/
namespace WidthPaper.FinalHard.RawTableau
open Blocks Block WidthPaper.VII
open Paper7.ReductionLanguages (Verifier PolyBound)
set_option autoImplicit false

def known (x : Word) : Word := marks x.length ++ false :: x
def width (C d : Nat) (x : Word) : Nat := C * (x.length+1)^d
def preludeWord (C d : Nat) (x : Word) : Word :=
  marks (width C d x) ++ false :: known x

theorem prelude_length (C d : Nat) (x : Word) :
    (preludeWord C d x).length = ((known x).length + width C d x) + 1 := by
  simp only [preludeWord,List.length_append,List.length_cons,marks_len]; omega

private abbrev D := 5
private abbrev I : Bank D := 0
private abbrev O : Bank D := 1
private abbrev R : Bank D := 2
private abbrev N : Bank D := 3
private abbrev W : Bank D := 4
private abbrev A : Bank D := 5
private abbrev T : Bank D := 6

private def st (i o r n w a t : Word) : Store D
  | ⟨0,_⟩ => i
  | ⟨1,_⟩ => o
  | ⟨2,_⟩ => r
  | ⟨3,_⟩ => n
  | ⟨4,_⟩ => w
  | ⟨5,_⟩ => a
  | ⟨_,_⟩ => t

private def saveTo (j : Bank D) : Option (Bool → Bool) :=
  if j = R then some id else if j=N then some (fun _ => true) else none

def prelude (C d : Nat) : Block D :=
  seq (all I saveTo) (seq (move R O) (seq (changeOne O (.push false))
    (seq (copyAdd N O T) (seq (changeOne O (.push false))
    (seq (changeOne N (.push true)) (seq (pushMarks W C)
    (seq (power N W A T d) (move W O))))))))

def preludeTime (C d n : Nat) : Nat :=
  (3*n+1) + ((3*n+1) + (2 + ((6*n+2) + (2 + (2 + ((2*C+1)
    + (powerCost (n+1) C d + (3*(C*(n+1)^d)+1))))))))

private theorem prelude_exec (C d : Nat) (x : Word) :
    (prelude C d).Run (st x [] [] [] [] [] []) (preludeTime C d x.length)
      (st [] (preludeWord C d x) [] (marks (x.length+1)) [] [] []) := by
  let n := x.length
  let s0 := st x [] [] [] [] [] []
  let s1 := st [] [] x.reverse (marks n) [] [] []
  let s2 := st [] x [] (marks n) [] [] []
  let s3 := st [] (false :: x) [] (marks n) [] [] []
  let s4 := st [] (known x) [] (marks n) [] [] []
  let s5 := st [] (false :: known x) [] (marks n) [] [] []
  let s6 := st [] (false :: known x) [] (marks (n+1)) [] [] []
  let s7 := st [] (false :: known x) [] (marks (n+1)) (marks C) [] []
  let s8 := st [] (false :: known x) [] (marks (n+1)) (marks (width C d x)) [] []
  have h0 := all_run I saveTo s0
  have e0 : scanned I saveTo s0 x [] = s1 := by
    funext j
    fin_cases j
    · rfl
    · rfl
    · change (x.map id).reverse ++ [] = x.reverse
      simp
    · change (x.map (fun _ => true)).reverse ++ [] = marks n
      simp [marks,n]
    · rfl
    · rfl
    · rfl
  change (all I saveTo).Run s0 (3*n+1) (scanned I saveTo s0 x []) at h0
  rw [e0] at h0
  have h1 := move_run R O (by decide) s1
  have e1 : put (put s1 R []) O (x.reverse.reverse ++ []) = s2 := by
    rw [List.reverse_reverse,List.append_nil]
    funext j; fin_cases j <;> rfl
  change (move R O).Run s1 (3*x.reverse.length+1) (put (put s1 R []) O (x.reverse.reverse ++ [])) at h1
  rw [List.length_reverse,e1] at h1
  have h2 := changeOne_run O (.push false) s2
  have e2 : put s2 O (false :: x) = s3 := by funext j; fin_cases j <;> rfl
  change (changeOne O (.push false)).Run s2 2 (put s2 O (false :: x)) at h2
  rw [e2] at h2
  have h3 := copyAdd_run (a:=N) (b:=O) (tmp:=T) (by decide) (by decide) (by decide) s3 n rfl rfl
  have e3 : put s3 O (marks n ++ s3 O) = s4 := by funext j; fin_cases j <;> rfl
  rw [e3] at h3
  have h4 := changeOne_run O (.push false) s4
  have e4 : put s4 O (false :: known x) = s5 := by funext j; fin_cases j <;> rfl
  change (changeOne O (.push false)).Run s4 2 (put s4 O (false :: known x)) at h4
  rw [e4] at h4
  have h5 := changeOne_run N (.push true) s5
  have e5 : put s5 N (true :: marks n) = s6 := by funext j; fin_cases j <;> rfl
  change (changeOne N (.push true)).Run s5 2 (put s5 N (true :: marks n)) at h5
  rw [e5] at h5
  have h6 := pushMarks_run W C s6
  have ee : marks C ++ s6 W = marks C := List.append_nil _
  have e6 : put s6 W (marks C) = s7 := by funext j; fin_cases j <;> rfl
  rw [ee,e6] at h6
  have h7 := power_run (a:=N) (b:=W) (acc:=A) (tmp:=T)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    s7 (n+1) C d rfl rfl rfl rfl
  have e7 : put s7 W (marks (C*(n+1)^d)) = s8 := by funext j; fin_cases j <;> rfl
  rw [e7] at h7
  have h8 := move_run W O (by decide) s8
  change (move W O).Run s8 (3*(marks (width C d x)).length+1)
    (put (put s8 W []) O ((marks (width C d x)).reverse ++ false :: known x)) at h8
  rw [marks_rev,marks_len] at h8
  have e8 : put (put s8 W []) O (marks (width C d x) ++ false :: known x) =
    st [] (preludeWord C d x) [] (marks (n+1)) [] [] [] := by funext j; fin_cases j <;> rfl
  rw [e8] at h8
  exact seq_run h0 (seq_run h1 (seq_run h2 (seq_run h3 (seq_run h4
    (seq_run h5 (seq_run h6 (seq_run h7 h8)))))))

theorem prelude_runs (C d : Nat) (x : Word) :
    (Program.primitive (prelude C d).machine).Runs x (preludeTime C d x.length)
      (preludeWord C d x) := by
  apply Program.Runs.primitive
  have hi : (prelude C d).machine.initial x =
    ⟨(prelude C d).entry,st x [] [] [] [] [] []⟩ := by
    unfold Machine.initial Block.machine
    congr 1; funext j; fin_cases j <;> rfl
  rw [hi]
  exact (prelude_exec C d x).physical

private theorem powCostPoly (C d : Nat) : PolyBound (fun n => powerCost n C d) := by
  induction d with
  | zero => exact PolyBound.constant 1
  | succ d ih =>
    have idp : PolyBound (fun n : Nat => n) := PolyBound.identity
    have u := (PolyBound.constant C).mul (idp.pow d)
    exact ih.add (((u.mul (((PolyBound.constant 6).mul idp).add (PolyBound.constant 5))).add
      (PolyBound.constant 1)).add (((PolyBound.constant 3).mul (u.mul idp)).add (PolyBound.constant 1)))

theorem prelude_poly (C d : Nat) : PolyBound (preludeTime C d) := by
  have a := PolyBound.identity
  have b := a.add (PolyBound.constant 1)
  have t := ((PolyBound.constant 3).mul a).add (PolyBound.constant 1)
  have v := ((PolyBound.constant 6).mul a).add (PolyBound.constant 2)
  have u := ((PolyBound.constant 3).mul ((PolyBound.constant C).mul (b.pow d))).add (PolyBound.constant 1)
  exact t.add (t.add ((PolyBound.constant 2).add (v.add ((PolyBound.constant 2).add
    ((PolyBound.constant 2).add ((PolyBound.constant (2*C+1)).add (((powCostPoly C d).comp b).add u)))))))

theorem known_append (x y : Word) : known x ++ y = pairWord x y := by
  simp [known,marks,pairWord,List.append_assoc]

end WidthPaper.FinalHard.RawTableau

#print axioms WidthPaper.FinalHard.RawTableau.prelude_runs
#print axioms WidthPaper.FinalHard.RawTableau.prelude_poly
