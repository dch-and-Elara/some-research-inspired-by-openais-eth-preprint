import ReductionTotalSpec
import ReductionSerializer

set_option autoImplicit false

namespace WidthPaper.ReductionComplete

open Emitter SignedLift

/-- On all binary inputs, both total functional routes produce a promised
instance and a valid logarithmic-width decomposition. -/
theorem totalInstance_positive (w : Word) (z : Bool) (g : Nat) :
    (totalInstance w z false g).ValidPath ∧ (totalInstance w z false g).UnitFree ∧
      (totalInstance w z false g).Positive ∧
      (totalInstance w z false g).width ≤ 251*Nat.log 2 (w.length+2) := by
  cases h : readCanonical w with
  | none =>
    simp only [totalInstance,canonicalInstance,h,
      fallbackInstance,Bool.false_eq_true,if_false]
    have hs := fixed_structure z false
    have hl := Nat.log_pos (by decide : 1 < 2) (show 2 ≤ w.length+2 by omega)
    exact ⟨fixed_path _ _,hs.2.1,hs.1,hs.2.2.2.2.trans (by omega)⟩
  | some s =>
    have he := readCanonical_sound h
    subst w
    obtain ⟨x,hx,v,p,u,wd⟩ := canonical_positive_checked s z g
    simpa [totalInstance,hx] using And.intro v (And.intro u (And.intro p wd))

private theorem no_old_has_clause (z : Bool) : (fixedInstance z false).clauses ≠ [] := by
  cases z <;> decide

theorem totalInstance_signed (w : Word) (z : Bool) (g : Nat) :
    let x := totalInstance w z true g
    x.ValidPath ∧ x.UnitFree ∧ x.Bipartite ∧ x.ReadAtMost 3 ∧
      (∀ v, (polarityIds false x.clauses).count v = 1 ∧ (polarityIds true x.clauses).count v ≤ 2) ∧
      numericGirth x g ∧ x.width ≤ 504*Nat.log 2 (w.length+2) := by
  cases h : readCanonical w with
  | none =>
    dsimp only
    have eq : totalInstance w z true g = SignedWord.fixedSigned g z false := by
      simp [totalInstance,canonicalInstance,h,fallbackInstance]
    rw [eq]
    obtain ⟨v,u,bi,r,wd,sign,gir,_,_⟩ :=
      liftNumbered_exact (fixedInstance z false) (fixed_path _ _)
        (fixed_structure _ _).2.1 (no_old_has_clause z) (fixed_structure _ _).1 g z
    have hs := (fixed_structure z false).2.2.2.2
    have hl := Nat.log_pos (by decide : 1 < 2) (show 2 ≤ w.length+2 by omega)
    exact ⟨v,u,bi,r,sign,gir,wd.trans (by omega)⟩
  | some s =>
    have he := readCanonical_sound h
    subst w
    obtain ⟨_,x,_,out,_,v,u,bi,r,sign,gir,wd,_⟩ := signed_checked_all s z g
    dsimp only
    have eq : totalInstance s.word z true g = x := by simp [totalInstance,out]
    rw [eq]
    exact ⟨v,u,bi,r,sign,gir,wd.trans (signedWidthBound_mul s.word)⟩

#print axioms totalInstance_positive
#print axioms totalInstance_signed

end WidthPaper.ReductionComplete


