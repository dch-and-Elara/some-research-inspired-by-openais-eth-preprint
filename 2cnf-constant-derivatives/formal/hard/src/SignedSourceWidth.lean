import MeasuredSourceJoin

set_option autoImplicit false

namespace WidthPaper.ReductionComplete.Normalize

/-- A machine which writes a word in the stated clock transfers its logarithmic
size to its original input. Integer logs here round down; the factor two pays
for one lost carry, even at tiny inputs. -/
theorem machineLogLengthTransfer {p : Program} {w y : Word} {t D : Nat}
    (run : p.Runs w t y) (clock : t ≤ (w.length+2)^D) :
    Nat.log 2 (y.length+2) ≤ (2*(D+2))*Nat.log 2 (w.length+2) := by
  let n := w.length+2
  let l := Nat.log 2 n
  have lt : n < 2^(l+1) := Nat.lt_pow_succ_log_self (by decide) _
  have lb : 1 ≤ l := Nat.log_pos (by decide) (show 2 ≤ w.length+2 by omega)
  have len : y.length+2 ≤ n^(D+2) := run_word_length_bound run clock
  have bound := len.trans (Nat.pow_le_pow_left lt.le (D+2))
  rw [← Nat.pow_mul] at bound
  have logs := Nat.log_mono_right (b:=2) bound
  rw [Nat.log_pow (by decide)] at logs
  have round : l+1 ≤ 2*l := by omega
  have up := Nat.mul_le_mul_right (D+2) round
  calc
    _ ≤ (l+1)*(D+2) := logs
    _ ≤ (2*l)*(D+2) := up
    _ = (2*(D+2))*Nat.log 2 (w.length+2) := by dsimp only [l,n]; ac_rfl

/-- Both bounds now refer to the same unprepared input, not to a semantic or
preloaded intermediate representation. Width is the width of the *supplied*
exact path, hence no use of an NP oracle for optimum treewidth. -/
theorem rawSignedJointEmitterSourceWidth (generators : MeasuredSATWordGenerators)
    (z : Bool) (g : Nat) (signed : CanonicalSignedRuns z g) (L : Word → Prop) (np : NP L) :
    ∃ (sat : Word → SAT3) (q : Program) (D W : Nat), 0 < W ∧
      q.Computes (fun w => (totalInstance (sat w).word z true g).word) (fun w => (w.length+2)^D) ∧
      ∀ w, let x := totalInstance (sat w).word z true g
        x.ValidPath ∧ SignedTargetPromise g x ∧ x.width ≤ W*Nat.log 2 (w.length+2) ∧
        (x.yes (if z then 0 else 1) ↔ L w) := by
  obtain ⟨sat,p,d,P,Y⟩ := generators L np
  obtain ⟨q,e,Q⟩ := signed
  let out := fun s : SAT3 => totalInstance s.word z true g
  refine ⟨sat,p.then q,_,504*(2*(d+2)),by omega,composeCanonicalEmitters (out:=out) P Q,fun w => ?_⟩
  obtain ⟨v,u,b,r,pol,gir,wd⟩ := totalInstance_signed (sat w).word z g
  obtain ⟨t,ht,actual⟩ := P w
  have lg := machineLogLengthTransfer actual ht
  have wd' := wd.trans (Nat.mul_le_mul_left 504 lg)
  rw [← Nat.mul_assoc] at wd'
  exact ⟨v,⟨u,b,r,pol,gir⟩,wd',
    (totalInstance_semantics (sat w).word z true g).trans ((sat3_language_encoded (sat w)).trans (Y w).symm)⟩

#print axioms machineLogLengthTransfer
#print axioms rawSignedJointEmitterSourceWidth

end WidthPaper.ReductionComplete.Normalize
