import ExplicitFields

set_option autoImplicit false
set_option linter.unusedSectionVars false

open CopyParity CopyParity.CNF

namespace WidthPaper.SignedLift

variable {n K K' : Nat} {cs ds : List (Literal n × Literal n)} {bs es : List (List (Fin n))}

private theorem walk_shape
    (bperm : List.Forall₂ List.Perm bs es)
    (cperm : cs.Perm ds) (valid : (PathInstance.mk n ds K' es).ValidPath) :
    (PathInstance.mk n cs K bs).ValidPath := by
  obtain ⟨len,hbags⟩ := List.forall₂_iff_get.mp bperm
  let cast : Fin bs.length ≃ Fin es.length := finCongr len
  have bags (i : Fin bs.length) : (bs.get i).Perm (es.get (cast i)) :=
    hbags i.val i.isLt (cast i).isLt
  constructor
  · intro v
    obtain ⟨i,hi⟩ := valid.1 v
    exact ⟨cast.symm i, (bags (cast.symm i)).mem_iff.mpr (by simpa using hi)⟩
  · constructor
    · intro c hc
      obtain ⟨i,h1,h2⟩ := valid.2.1 c (cperm.mem_iff.mp hc)
      exact ⟨cast.symm i, (bags (cast.symm i)).mem_iff.mpr (by simpa using h1),
        (bags (cast.symm i)).mem_iff.mpr (by simpa using h2)⟩
    · intro v i j k hij hjk hi hk
      apply (bags j).mem_iff.mpr
      exact valid.2.2 v (cast i) (cast j) (cast k) hij hjk
        ((bags i).mem_iff.mp hi) ((bags k).mem_iff.mp hk)

private theorem fold_lengths (perm : List.Forall₂ List.Perm bs es) (init : Nat) :
    bs.foldl (fun w b => max w b.length) init = es.foldl (fun w b => max w b.length) init := by
  induction perm generalizing init with
  | nil => rfl
  | cons head rest ih => simp only [List.foldl_cons,head.length_eq]; apply ih

/-- Transfer all finite promises and both parity decisions to the actual
enumerated fields. Positions on the path and the budget are unchanged. -/
theorem compact_field_transfer
    (budget : K=K') (cperm : cs.Perm ds) (bperm : List.Forall₂ List.Perm bs es) (g : Nat) :
    let x := PathInstance.mk n cs K bs
    let y := PathInstance.mk n ds K' es
    (y.ValidPath → x.ValidPath) ∧
    (y.UnitFree → x.UnitFree) ∧ (y.Bipartite → x.Bipartite) ∧
    (y.ReadAtMost 3 → x.ReadAtMost 3) ∧ x.width=y.width ∧
    (∀ sign i, (polarityIds sign x.clauses).count i=(polarityIds sign y.clauses).count i) ∧
    (numericGirth y g → numericGirth x g) ∧
    (∀ target, x.yes target ↔ y.yes target) := by
  let x := PathInstance.mk n cs K bs
  let y := PathInstance.mk n ds K' es
  refine ⟨walk_shape bperm cperm,?_,?_,?_,?_,?_,?_,?_⟩
  · exact fun h c hc => h c (cperm.mem_iff.mp hc)
  · rintro ⟨f,h⟩
    exact ⟨f,fun c hc => h c (cperm.mem_iff.mp hc)⟩
  · intro h i
    have eq : x.incidence i = y.incidence i := by
      change (cs.flatMap (fun c => [c.1.index,c.2.index])).count i =
        (ds.flatMap (fun c => [c.1.index,c.2.index])).count i
      exact (cperm.flatMap_right (fun c => [c.1.index,c.2.index])).count_eq i
    rw [eq]
    exact h i
  · exact congrArg (fun maxBag : Nat => maxBag-1) (fold_lengths bperm 0)
  · intro sign i
    apply List.Perm.count_eq
    exact cperm.flatMap_right _
  · intro h k hk f hf adj
    apply h k hk f hf
    intro i
    obtain ⟨c,hc,rel⟩ := adj i
    exact ⟨c,cperm.mem_iff.mp hc,rel⟩
  · intro target
    have eval (a : Fin n → Bool) : x.eval a = y.eval a := by
      apply Bool.eq_iff_iff.mpr
      simp only [PathInstance.eval,List.all_eq_true]
      exact ⟨fun h c hc => h c (cperm.mem_iff.mpr hc),fun h c hc => h c (cperm.mem_iff.mp hc)⟩
    have projected (s : Finset (Fin n)) (a : Fin n → Bool) :
        x.derivative s a = y.derivative s a := by
      simp only [PathInstance.derivative,eval]
      rfl
    have eq : x.budget=y.budget := budget
    change (∃ s : Finset (Fin n), s.Nonempty ∧ s.card ≤ x.budget ∧
      ∀ a, x.derivative s a = target) ↔
      ∃ s : Finset (Fin n), s.Nonempty ∧ s.card ≤ y.budget ∧ ∀ a, y.derivative s a = target
    simp only [eq,projected]
    rfl

#print axioms compact_field_transfer
end WidthPaper.SignedLift

