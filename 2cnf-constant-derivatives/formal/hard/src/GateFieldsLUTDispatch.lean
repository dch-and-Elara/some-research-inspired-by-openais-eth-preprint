import GateFieldsPhysicalJoin
set_option autoImplicit false
namespace WidthPaper.FinalHard.RawTableau.GateFields

open Paper7.WordSimulation Paper7.WordSimulation.MultiTape.RelativeSSA
open WidthPaper.Emitter WidthPaper.FinalHard.Blocks WidthPaper.FinalHard.Blocks.Block
open WidthPaper.ReductionComplete.Normalize WidthPaper.ReadTwo WidthPaper.ReductionComplete.StackWire
open RawTableau.CounterStack RawTableau.PhysicalFields

/-- Finite unrolled control, independent of the encoded LUT. At most fuel
actual pops occur; the untouched store is preserved up to the chosen run. -/
def selectUnary {d : Nat} (op : Bank d) (branches : Nat → Block d) : Nat → Nat → Block d
  | off,0 => branches off
  | off,k+1 => test (nonempty op)
      (seq (changeOne op .pop) (selectUnary op branches (off+1) k))
      (branches off)

theorem selectUnary_runs {d : Nat} (op : Bank d) (b : Nat → Block d) (off fuel n : Nat)
    (s out : Store d) (t : Nat) (seen : s op = marks n) (fit : n≤fuel)
    (leaf : (b (off+n)).Run (put s op []) t out) :
    ∃ u ≤ t+3*n+1, (selectUnary op b off fuel).Run s u out := by
  induction fuel generalizing off n s with
  | zero =>
    have e : n=0 := by omega
    subst n
    have ee : put s op []=s := by rw [←marks_zero,←seen,put_same]
    exact ⟨t,by omega,by simpa [selectUnary,ee] using leaf⟩
  | succ k ih =>
    cases n with
    | zero =>
      have ee : put s op []=s := by rw [←marks_zero,←seen,put_same]
      have r : (b off).Run s t out := by simpa [ee] using leaf
      have empty : nonempty op (tops s)=false := by simp [nonempty,tops,seen]
      exact ⟨_,by omega,test_no empty r⟩
    | succ n =>
      let mid := put s op (marks n)
      have fst : (changeOne op .pop).Run s 2 mid := by
        have a := changeOne_run op .pop s
        rw [seen] at a
        exact a
      have bits : mid op = marks n := put_here _ _ _
      have l : (b ((off+1)+n)).Run (put mid op []) t out := by
        simpa only [mid,put_again,show (off+1)+n=off+(n+1) by omega] using leaf
      obtain ⟨u,hu,snd⟩ := ih (off+1) n mid bits (by omega) l
      have present : nonempty op (tops s)=true := by
        simp only [nonempty,tops,seen]; rfl
      have r := test_yes (no:=b off) present (seq_run fst snd)
      exact ⟨_,by omega,r⟩

def lutOfNat (k : Nat) : Fin 16 := ⟨k%16,Nat.mod_lt _ (by decide)⟩

theorem lutOfNat_value (f : Fin 16) : lutOfNat f.val=f := by
  apply Fin.ext
  exact Nat.mod_eq_of_lt f.isLt

/-- One fixed code block selects among all 16 native LUTs according to the
consumed unary op bank, not according to the mathematical gate argument. -/
def dynamicFourRows {d : Nat} (dst x y z op : Bank d) :
    Block (d+FinalHard.unaryField.work+2) :=
  selectUnary (firstBanks d FinalHard.unaryField.work op)
    (fun k=>emitAll dst (fourRows x y z (MultiTape.Interpreter.truth (lutOfNat k)))) 0 15

theorem dynamicFourRows_runs {d : Nat} (dst x y z op : Bank d) (f : Bank d → Nat) (s : Store d)
    (w m j : Nat) (g : Gate) (hj : j ≤ m) (opval : s op = marks g.lut.val) (od : dst≠op)
    (hx : f x = addr w m j g.x) (hy : f y = addr w m j g.y) (hz : f z = outAddr w m j)
    (live : ∀ i, i=x ∨ i=y ∨ i=z → i≠dst ∧ i≠op ∧ s i = marks (f i)) :
    ∃ t ≤ 28*(18*(w+m)+16*(8*(w+m+1)^2+2)+8)+47,
      (dynamicFourRows dst x y z op).Run (twoStores s PhysicalFields.blank) t
        (twoStores (put (put s op []) dst ((fieldsWire (gateFields w m j g)).reverse++s dst))
          PhysicalFields.blank) := by
  let b : Nat → Block (d+FinalHard.unaryField.work+2) := fun k =>
    emitAll dst (fourRows x y z (MultiTape.Interpreter.truth (lutOfNat k)))
  have ok (i : Bank d) (h : i=x ∨ i=y ∨ i=z) :
      i≠dst ∧ (put s op []) i=marks (f i) :=
    ⟨(live i h).1,(put_other _ (live i h).2.1 _).trans (live i h).2.2⟩
  obtain ⟨t,ht,rows⟩ := physical_gateFields_runs dst x y z f (put s op []) w m j g hj hx hy hz ok
  rw [put_other _ od _] at rows
  let op' := firstBanks d FinalHard.unaryField.work op
  have v : (twoStores s PhysicalFields.blank) op'=marks g.lut.val := by
    simpa [op'] using opval
  have l : (b (0+g.lut.val)).Run (put (twoStores s PhysicalFields.blank) op' []) t
      (twoStores (put (put s op []) dst ((fieldsWire (gateFields w m j g)).reverse++s dst))
          PhysicalFields.blank) := by
    simpa [b,op',lutOfNat_value] using rows
  obtain ⟨u,hu,r⟩ := selectUnary_runs op' b 0 15 g.lut.val _ _ t v (by have := g.lut.isLt;omega) l
  exact ⟨u,by have := g.lut.isLt; omega,r⟩

#print axioms dynamicFourRows_runs
end WidthPaper.FinalHard.RawTableau.GateFields
