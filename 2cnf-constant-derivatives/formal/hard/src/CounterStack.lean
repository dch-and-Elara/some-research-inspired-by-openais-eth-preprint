import RawTableauPrelude
import Paper7.WordMultiTapeCounterControl
namespace WidthPaper.FinalHard.RawTableau.CounterStack
open WidthPaper.FinalHard.Blocks WidthPaper.FinalHard.Blocks.Block

set_option autoImplicit false
variable {k K : Nat} {Z : Type}

def pushWord (o : Bank K) : Word → Block K
  | [] => skip
  | bit::xs => seq (changeOne o (.push bit)) (pushWord o xs)

theorem pushWord_runs (o : Bank K) (xs : Word) (s : Store K) :
    (pushWord o xs).Run s (2*xs.length+1) (put s o (xs.reverse ++ s o)) := by
  induction xs generalizing s with
  | nil => simpa [pushWord] using (skip_run s)
  | cons bit xs ih =>
    have fst := changeOne_run o (.push bit) s
    have snd := ih (put s o (bit::s o))
    rw [put_here,put_again] at snd
    have he : xs.reverse ++ bit :: s o = (bit :: xs).reverse ++ s o := by
      rw [List.reverse_cons,List.append_assoc]; rfl
    rw [he] at snd
    have ht : 2 + (2*xs.length+1) = 2*(bit::xs).length+1 := by simp; omega
    exact ht ▸ seq_run fst snd

structure Layout (k K : Nat) where
  reg : Fin k → Bank K
  inj : Function.Injective reg
  out : Bank K
  sep : ∀ i, reg i ≠ out

def Code (lay : Layout k K) (enc : Z → Word) : Paper7.WordSimulation.MultiTape.CounterCode.Stmt Z k → Block K
  | .skip => skip
  | .inc i => changeOne (lay.reg i) (.push true)
  | .dec i => changeOne (lay.reg i) .pop
  | .emit z => pushWord lay.out (enc z)
  | .seq a b => seq (Code lay enc a) (Code lay enc b)
  | .cond i y n => test (nonempty (lay.reg i)) (Code lay enc n) (Code lay enc y)
  | .loop i a => loop (nonempty (lay.reg i)) (Code lay enc a)

structure Matches (lay : Layout k K) (enc : Z → Word) (tail : Word)
    (ref : Paper7.WordSimulation.MultiTape.CounterCode.Stmt.Store Z k) (s : Store K) : Prop where
  reg : ∀ i, s (lay.reg i) = marks (ref.reg i)
  out : s lay.out = (ref.out.flatMap enc).reverse ++ tail

def Untouched (lay : Layout k K) (s t : Store K) : Prop :=
  ∀ i, i ≠ lay.out → (∀ j, i ≠ lay.reg j) → t i = s i

private theorem untouched_refl (lay : Layout k K) (s : Store K) : Untouched lay s s := fun _ _ _ => rfl
private theorem untouched_trans {lay : Layout k K} {s m t : Store K}
    (a : Untouched lay s m) (b : Untouched lay m t) : Untouched lay s t :=
  fun i h j => (b i h j).trans (a i h j)

private theorem set_register {lay : Layout k K} {enc : Z → Word} {tail : Word}
    {r : Paper7.WordSimulation.MultiTape.CounterCode.Stmt.Store Z k} {s : Store K} (h : Matches lay enc tail r s) (i : Fin k) (n : Nat) :
    Matches lay enc tail {r with reg := Paper7.WordSimulation.MultiTape.CounterCode.update r.reg i n} (put s (lay.reg i) (marks n)) ∧
      Untouched lay s (put s (lay.reg i) (marks n)) := by
  constructor
  · constructor
    · intro j
      by_cases e : j=i
      · subst j; simp [Paper7.WordSimulation.MultiTape.CounterCode.update]
      · rw [put_other _ (fun he => e (lay.inj he))]
        simpa [Paper7.WordSimulation.MultiTape.CounterCode.update,e] using h.reg j
    · rw [put_other _ (lay.sep i).symm]; exact h.out
  · exact fun j _ hj => put_other _ (hj i) _

private theorem set_output {lay : Layout k K} {enc : Z → Word} {tail : Word}
    {r : Paper7.WordSimulation.MultiTape.CounterCode.Stmt.Store Z k} {s : Store K} (h : Matches lay enc tail r s) (z : Z) :
    Matches lay enc tail {r with out:=r.out++[z]} (put s lay.out ((enc z).reverse++s lay.out)) ∧
      Untouched lay s (put s lay.out ((enc z).reverse++s lay.out)) := by
  constructor
  · constructor
    · intro i; rw [put_other _ (lay.sep i)]; exact h.reg i
    · rw [put_here,h.out]; simp [List.append_assoc]
  · exact fun i hi _ => put_other _ hi _

private theorem is_zero {lay : Layout k K} {enc : Z → Word} {tail : Word}
    {r : Paper7.WordSimulation.MultiTape.CounterCode.Stmt.Store Z k} {s : Store K} (h : Matches lay enc tail r s) (i : Fin k) :
    nonempty (lay.reg i) (tops s) = decide (r.reg i ≠ 0) := by
  simp only [nonempty,tops,h.reg i]
  cases h0 : r.reg i <;> rfl

theorem costed {lay : Layout k K} {enc : Z → Word} {b : Nat} (hb : ∀ z, (enc z).length ≤ b)
    {a : Paper7.WordSimulation.MultiTape.CounterCode.Stmt Z k} {r f : Paper7.WordSimulation.MultiTape.CounterCode.Stmt.Store Z k} {n : Nat} (run : Paper7.WordSimulation.MultiTape.CounterCode.Stmt.Does a r n f)
    (tail : Word) (s : Store K) (h : Matches lay enc tail r s) :
    ∃ t ≤ (2*b+3)*n, ∃ u, (Code lay enc a).Run s t u ∧
      Matches lay enc tail f u ∧ Untouched lay s u := by
  induction run generalizing s with
  | skip r =>
    exact ⟨1,by omega,s,skip_run s,h,untouched_refl lay s⟩
  | inc r i =>
    obtain ⟨hr,hu⟩ := set_register h i (r.reg i+1)
    have ht := changeOne_run (lay.reg i) (.push true) s
    change (changeOne (lay.reg i) (.push true)).Run s 2 (put s (lay.reg i) (true::s (lay.reg i))) at ht
    rw [h.reg i,marks_cons] at ht
    exact ⟨2,by omega,_,ht,hr,hu⟩
  | dec r i =>
    obtain ⟨hr,hu⟩ := set_register h i (r.reg i-1)
    have ht := changeOne_run (lay.reg i) .pop s
    have eq : StackOp.pop.apply (s (lay.reg i)) = marks (r.reg i-1) := by
      rw [h.reg i]; cases r.reg i <;> rfl
    rw [eq] at ht
    exact ⟨2,by omega,_,ht,hr,hu⟩
  | emit r z =>
    obtain ⟨hr,hu⟩ := set_output h z
    exact ⟨_,by have hh := hb z; omega,_,pushWord_runs _ _ s,hr,hu⟩
  | seq _ _ first next =>
    obtain ⟨t,ht,v,hv,hm,hu⟩ := first s h
    obtain ⟨u,hn,a,ha,hf,hi⟩ := next v hm
    exact ⟨t+u,by rw [Nat.mul_add];omega,a,seq_run hv ha,hf,untouched_trans hu hi⟩
  | yes hz _ ih =>
    obtain ⟨t,ht,v,hv,hm,hu⟩ := ih s h
    refine ⟨_,?_,v,test_no (by rw [is_zero h,hz];rfl) hv,hm,hu⟩
    rw [Nat.mul_add]; omega
  | no hz _ ih =>
    obtain ⟨t,ht,v,hv,hm,hu⟩ := ih s h
    refine ⟨_,?_,v,test_yes (by rw [is_zero h];simp [hz]) hv,hm,hu⟩
    rw [Nat.mul_add]; omega
  | stop hz =>
    exact ⟨1,by omega,s,loop_done (by rw [is_zero h,hz];rfl),h,untouched_refl lay s⟩
  | again hz _ _ first next =>
    obtain ⟨t,ht,v,hv,hm,hu⟩ := first s h
    obtain ⟨u,hn,a,ha,hf,hi⟩ := next v hm
    refine ⟨_,?_,a,loop_step (by rw [is_zero h];simp [hz]) hv ha,hf,untouched_trans hu hi⟩
    rw [Nat.mul_add,Nat.mul_add];omega

end WidthPaper.FinalHard.RawTableau.CounterStack
#print axioms WidthPaper.FinalHard.RawTableau.CounterStack.costed
