import ScheduleTransport
import StackArithmetic

set_option autoImplicit false

namespace WidthPaper.ReductionComplete.Normalize

open FinalHard.Blocks ReadTwo

/-- Each operation adds either a small literal or one register to
another. The interpretation is ordinary unary work on existing banks. -/
inductive CrownAdd {k : Nat} (scratch : Bank k)
  | literal (dst : Bank k) (v : Nat) (d : dst ≠ scratch)
  | register (src dst : Bank k) (sd : src ≠ dst) (sa : src ≠ scratch) (da : dst ≠ scratch)

namespace CrownAdd

variable {k : Nat} {scratch : Bank k}

def block : CrownAdd scratch → Block k
  | .literal dst v _ => pushMarks dst v
  | .register a b _ _ _ => copyAdd a b scratch

def finish (s : Store k) : CrownAdd scratch → Store k
  | .literal dst v _ => put s dst (marks v++s dst)
  | .register a b _ _ _ => put s b (s a++s b)

def span (s : Store k) : CrownAdd scratch → Nat
  | .literal _ v _ => 2*v+1
  | .register a _ _ _ _ => 6*(s a).length+2

def keepsMarks (s : Store k) : Prop := ∀ i, s i = marks (s i).length

theorem step_runs (s : Store k) (e : CrownAdd scratch) (compact : keepsMarks s)
    (clean : s scratch = []) :
    e.block.Run s (e.span s) (e.finish s) := by
  cases e with
  | literal dst v dis =>
    exact pushMarks_run dst v s
  | register a b ab as bs =>
    have r := copyAdd_run ab as bs s (s a).length (compact a) clean
    rw [← compact a] at r
    exact r

theorem step_clean (s : Store k) (e : CrownAdd scratch) (clean : s scratch = []) :
    e.finish s scratch = [] := by
  cases e with
  | literal dst v neq => exact (put_other _ neq.symm _).trans clean
  | register a b _ _ neq => exact (put_other _ neq.symm _).trans clean

private theorem putKeepsMarks (s : Store k) (dst : Bank k) (v : Nat) (inv : keepsMarks s) :
    keepsMarks (put s dst (marks v)) := by
  intro j
  by_cases h : j = dst
  · subst j
    simp only [put_here,marks_len]
  · rw [put_other _ h]
    exact inv j

theorem step_marks (s : Store k) (e : CrownAdd scratch) (inv : keepsMarks s) :
    keepsMarks (e.finish s) := by
  cases e with
  | literal dst v d =>
    apply Eq.mpr (congrArg keepsMarks
      (show put s dst (marks v++s dst) = put s dst (marks (v+(s dst).length)) by
        exact congrArg (put s dst) ((congrArg (marks v ++ ·) (inv dst)).trans
          (marks_concat v (s dst).length))))
    exact putKeepsMarks s dst _ inv
  | register a b d da db =>
    apply Eq.mpr (congrArg keepsMarks
      (show put s b (s a++s b) = put s b (marks ((s a).length+(s b).length)) by
        have h := (congrArg₂ List.append (inv a) (inv b)).trans
          (marks_concat (s a).length (s b).length)
        exact congrArg (put s b) h))
    exact putKeepsMarks s b _ inv

def planBlock (p : List (CrownAdd scratch)) : Block k :=
  p.foldr (fun e remaining => e.block.seq remaining) Block.skip

def planFinish (p : List (CrownAdd scratch)) (s : Store k) : Store k := p.foldl finish s

def planTime : List (CrownAdd scratch) → Store k → Nat
  | [], _ => 1
  | e::p, s => e.span s+planTime p (e.finish s)

theorem plan_runs (p : List (CrownAdd scratch)) (s : Store k) (inv : keepsMarks s)
    (clean : s scratch = []) :
    (planBlock p).Run s (planTime p s) (planFinish p s) := by
  induction p generalizing s with
  | nil => exact Block.skip_run s
  | cons e p ih =>
    exact Block.seq_run (step_runs s e inv clean)
      (ih _ (step_marks s e inv) (step_clean s e clean))

def literalsAtMost (M : Nat) : CrownAdd scratch → Prop
  | .literal _ v _ => v ≤ M
  | .register .. => True

private theorem step_bound (s : Store k) (e : CrownAdd scratch) (M : Nat)
    (bound : boundedStore s M) (small : literalsAtMost M e) :
    e.span s ≤ 6*M+2 ∧ boundedStore (e.finish s) (2*M) := by
  cases e with
  | literal dst v d =>
    change v ≤ M at small
    have bd := bound dst
    have size : (marks v++s dst).length ≤ 2*M := by
      rw [List.length_append,marks_len]
      omega
    refine ⟨?_,(fun j => ?_)⟩
    · change 2*v+1 ≤ 6*M+2
      omega
    · have big : boundedStore s (2*M) := fun j => (bound j).trans (by omega)
      exact boundedStore.put big _ _ size j
  | register a b ab as bs =>
    have x := bound a
    have y := bound b
    have size : (s a++s b).length ≤ 2*M := by
      rw [List.length_append]
      omega
    refine ⟨?_,(fun j => ?_)⟩
    · change 6*(s a).length+2 ≤ _
      omega
    · have big : boundedStore s (2*M) := fun j => (bound j).trans (by omega)
      exact boundedStore.put big _ _ size j

theorem planTime_bound (p : List (CrownAdd scratch)) (s : Store k) (M : Nat)
    (bound : boundedStore s M) (small : ∀ e ∈ p, literalsAtMost M e) :
    planTime p s ≤ (6*(2^p.length*M)+2)*p.length+1 := by
  induction p generalizing s M with
  | nil => simp [planTime]
  | cons e p ih =>
    obtain ⟨a,b⟩ := step_bound s e M bound (small e List.mem_cons_self)
    have sm : ∀ q ∈ p, literalsAtMost (2*M) q := by
      intro q h
      have hq := small q (List.mem_cons_of_mem _ h)
      cases q with
      | literal dst n neq =>
        change n ≤ M at hq
        change n ≤ 2*M
        omega
      | register a b ab ha hb => trivial
    have y := ih (e.finish s) (2*M) b sm
    have power : 2^p.length*(2*M) = 2^(p.length+1)*M := by rw [pow_succ,Nat.mul_assoc]
    rw [power] at y
    have le : M ≤ 2^(p.length+1)*M := by
      have pos : 0 < (2 : Nat)^(p.length+1) := pow_pos (by decide) _
      simpa only [Nat.one_mul] using Nat.mul_le_mul_right M (Nat.succ_le_of_lt pos)
    simp only [List.length_cons,Nat.mul_succ,planTime]
    omega

end CrownAdd

#print axioms CrownAdd.plan_runs
#print axioms CrownAdd.planTime_bound

end WidthPaper.ReductionComplete.Normalize

