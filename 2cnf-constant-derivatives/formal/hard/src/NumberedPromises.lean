import SignedEndpoint

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unnecessarySeqFocus false

open CopyParity.CNF CNFLayout

namespace WidthPaper.SignedLift

def polarityIds {n : Nat} (sign : Bool) (cs : List (Literal n × Literal n)) : List (Fin n) :=
  cs.flatMap fun c =>
    (if c.1.sign = sign then [c.1.index] else []) ++
    (if c.2.sign = sign then [c.2.index] else [])

private theorem polarity_numbered {V : Type} {n : Nat} (e : V ≃ Fin n) (F : Formula V)
    (K : Nat) (bags : List (List V)) (sign : Bool) :
    polarityIds sign (formulaInstance e F K bags).clauses = (polarity sign F).map e := by
  induction F with
  | nil => rfl
  | cons c cs ih =>
    rcases c with ⟨⟨u,a⟩,⟨v,b⟩⟩
    change polarityIds sign
        ((⟨e u,a⟩,⟨e v,b⟩) :: (formulaInstance e cs K bags).clauses) = _
    simp only [polarityIds,List.flatMap_cons,polarity,List.map_append]
    change (_ ++ polarityIds sign (formulaInstance e cs K bags).clauses) = _
    rw [ih]
    cases sign <;> cases a <;> cases b <;> rfl

private theorem incidence_split {n : Nat} (cs : List (Literal n × Literal n)) (i : Fin n) :
    (cs.flatMap (fun c => [c.1.index,c.2.index])).count i =
      (polarityIds false cs).count i + (polarityIds true cs).count i := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    rcases c with ⟨⟨u,a⟩,⟨v,b⟩⟩
    cases a <;> cases b <;>
      simp [polarityIds,List.count_cons] at ih ⊢ <;> omega

theorem numbered_read_three {V : Type} [DecidableEq V] [Fintype V] {L n : Nat}
    (e : CycleCopy V L ≃ Fin n)
    (F : Formula (CycleCopy V L)) (K : Nat) (bags : List (List (CycleCopy V L)))
    (proof : ∀ v, (polarity false F).count v=1 ∧ (polarity true F).count v≤2) :
    let x := formulaInstance e F K bags
    x.ReadAtMost 3 ∧ ∀ i, (polarityIds false x.clauses).count i=1 ∧
      (polarityIds true x.clauses).count i≤2 := by
  let x := formulaInstance e F K bags
  have counts (i : Fin n) : (polarityIds false x.clauses).count i=1 ∧
      (polarityIds true x.clauses).count i≤2 := by
    let v := e.symm i
    have neg := List.count_map_of_injective (polarity false F) e e.injective v
    have pos := List.count_map_of_injective (polarity true F) e e.injective v
    dsimp [v] at neg pos
    simp only [Equiv.apply_symm_apply] at neg pos
    rw [polarity_numbered e F K bags false, polarity_numbered e F K bags true]
    rw [neg,pos]
    exact proof v
  refine ⟨?_,counts⟩
  intro i
  change (x.clauses.flatMap fun c => [c.1.index,c.2.index]).count i ≤ 3
  rw [incidence_split]
  have h := counts i
  omega

def numericEdge (x : PathInstance) (u v : Fin x.n) : Prop :=
  ∃ c ∈ x.clauses,
    (c.1.index=u ∧ c.2.index=v) ∨ (c.1.index=v ∧ c.2.index=u)

def numericGirth (x : PathInstance) (g : Nat) : Prop :=
  ∀ (k : Nat), 3 ≤ k → ∀ f : Fin k → Fin x.n, Function.Injective f →
    (∀ i, numericEdge x (f i) (f (next i))) → g ≤ k

theorem numbered_girth {V : Type} [Fintype V] {L n : Nat}
    (e : CycleCopy V L ≃ Fin n) (F : Formula (CycleCopy V L)) (K : Nat)
    (bags : List (List (CycleCopy V L))) (g : Nat) (h : HasGirthAtLeast F g) :
    numericGirth (formulaInstance e F K bags) g := by
  intro k hk f inj adj
  apply h k hk (e.symm ∘ f) (e.symm.injective.comp inj)
  intro i
  obtain ⟨c,hc,relation⟩ := adj i
  obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hc
  rcases relation with ⟨a,b⟩ | ⟨a,b⟩
  · exact Or.inl ⟨d,hd,by simpa using congrArg e.symm a,by simpa using congrArg e.symm b⟩
  · exact Or.inr ⟨d,hd,by simpa using congrArg e.symm a,by simpa using congrArg e.symm b⟩

#print axioms numbered_read_three
#print axioms numbered_girth
end WidthPaper.SignedLift

