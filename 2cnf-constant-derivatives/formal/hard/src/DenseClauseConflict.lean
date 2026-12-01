import DenseNormalizeCompare
import DenseNormalizeClause

set_option autoImplicit false

namespace WidthPaper.ReductionComplete.Normalize

open FinalHard.Blocks ReadTwo

private def id_range (i : Fin 3) : (idBank i).val ∈ ([3,4,5] : List Nat) := by
  fin_cases i <;> decide

private theorem id_injective : Function.Injective idBank := by
  intro a b h
  have e := congrArg Fin.val h
  fin_cases a <;> fin_cases b <;> first | rfl | contradiction

def sign_top (s : Store 12) (i : Fin 3) : Bool :=
  ((s (signBank i)).head?).getD false

def detect (i j : Fin 3) (h : i ≠ j) : Block 12 :=
  let compare₁ := compareAt (idBank i) (idBank j) (id_range i) (id_range j)
    (fun e => h (id_injective e))
  let compare₂ := compareAt (idBank j) (idBank i) (id_range j) (id_range i)
    (fun e => h (id_injective e.symm))
  compare₁.seq (compare₂.seq ((Block.atom fun v k =>
    if k = 12 then .pop else if k = 10 then .push ((v 12).getD false) else .keep).seq
    (Block.atom fun v k =>
      if k = 12 ∨ k = 10 then .pop
      else if k = 1 then .push (conflict ((v (signBank i)).getD false)
        ((v (signBank j)).getD false) ((v 12).getD false) ((v 10).getD false)) else .keep)))

private theorem data_ne (i : Fin 3) :
    idBank i ≠ 1 ∧ idBank i ≠ 10 ∧ idBank i ≠ 11 ∧ idBank i ≠ 12 := by fin_cases i <;> decide

private theorem sign_ne (i : Fin 3) :
    signBank i ≠ 1 ∧ signBank i ≠ 10 ∧ signBank i ≠ 12 := by fin_cases i <;> decide

/-- Both strict comparisons are executed on the actual binary stacks.
A single conflict bit is appended and the operands and other stacks
remain available to the enclosing clause loop. -/
theorem detect_runs {n : Nat} (i j : Fin 3) (ne : i ≠ j) (s : Store 12)
    (a b : Literal n) (hi : s (idBank i) = StackHeader.payload a.index.val)
    (hj : s (idBank j) = StackHeader.payload b.index.val)
    (si : sign_top s i = a.sign) (sj : sign_top s j = b.sign)
    (x : s 10 = []) (y : s 11 = []) :
    ∃ t ≤ 4*min (s (idBank i)).length (s (idBank j)).length+10,
      (detect i j ne).Run s t (put s 1 ((b == CNFTrace.opposite a)::s 1)) := by
  let u := decide (a.index.val < b.index.val)
  let v := decide (b.index.val < a.index.val)
  let staged := put s 12 (u::s 12)
  have hne : idBank i ≠ idBank j := fun e => ne (id_injective e)
  obtain ⟨ta,tfit,first⟩ := compareAt_runs (idBank i) (idBank j) (id_range i) (id_range j) hne
    s a.index.val b.index.val hi hj x y
  have hi' : staged (idBank i) = s (idBank i) := put_other s (data_ne i).2.2.2 _
  have hj' : staged (idBank j) = s (idBank j) := put_other s (data_ne j).2.2.2 _
  have x' : staged 10 = [] := x
  have y' : staged 11 = [] := y
  obtain ⟨tb,sfit,second⟩ := compareAt_runs (idBank j) (idBank i) (id_range j) (id_range i) (Ne.symm hne)
    staged b.index.val a.index.val (hj'.trans hj) (hi'.trans hi) x' y'
  let both := put s 12 (v::u::s 12)
  have sq : put staged 12 (v::staged 12) = both := by simp [both,staged]
  rw [sq] at second
  let stash := put staged 10 [v]
  let apart : Tops 12 → Ops 12 := fun d k =>
    if k = 12 then .pop else if k = 10 then .push ((d 12).getD false) else .keep
  have view₁ : update (apart (tops both)) both = stash := by
    funext k
    by_cases a : k = 12 <;> by_cases b : k = 10 <;>
      simp_all [apart,tops,update,StackOp.apply,stash,staged,both,put]
  let finish : Tops 12 → Ops 12 := fun d k =>
    if k = 12 ∨ k = 10 then .pop
    else if k = 1 then .push (conflict ((d (signBank i)).getD false)
      ((d (signBank j)).getD false) ((d 12).getD false) ((d 10).getD false)) else .keep
  have hsi : (tops stash (signBank i)).getD false = a.sign := by
    change ((stash (signBank i)).head?).getD false = _
    dsimp only [stash,staged]
    rw [put_other _ (sign_ne i).2.1,put_other _ (sign_ne i).2.2]
    exact si
  have hsj : (tops stash (signBank j)).getD false = b.sign := by
    change ((stash (signBank j)).head?).getD false = _
    dsimp only [stash,staged]
    rw [put_other _ (sign_ne j).2.1,put_other _ (sign_ne j).2.2]
    exact sj
  have view₂ : update (finish (tops stash)) stash = put s 1 ((b == CNFTrace.opposite a)::s 1) := by
    funext k
    have conflict' : conflict a.sign b.sign u v = (b == CNFTrace.opposite a) :=
      conflict_exact a b
    by_cases c : k = 1 <;> by_cases d : k = 12 <;> by_cases e : k = 10 <;>
      simp_all [finish,tops,update,StackOp.apply,stash,staged,put]
  have run := Block.seq_run first (Block.seq_run second
    (Block.seq_run (view₁ ▸ Block.atom_run apart both) (view₂ ▸ Block.atom_run finish stash)))
  rw [hi',hj',min_comm] at sfit
  exact ⟨ta+(tb+(2+2)),by omega,run⟩

#print axioms detect_runs

end WidthPaper.ReductionComplete.Normalize

