import Paper7SATBridge
import CircuitSATWord

namespace WidthPaper.VII

open Paper7.CircuitEncoding

set_option autoImplicit false

variable {n : Nat}

/-- Pin the first x.length primary positions of the ordinary tableau. The
input bits supplied to the reduction are the values of the unit clauses. -/
def pinInputs (c : Circuit (Fin n)) (x : Word) (hx : x.length ≤ n) : SAT3 :=
  ⟨n+c.gates,(satInstance c).clauses ++ List.ofFn (fun i : Fin x.length =>
    [⟨finSumFinEquiv (Sum.inl ⟨i.val,i.isLt.trans_le hx⟩),x.get i⟩]),by
    intro cl hc
    rcases List.mem_append.mp hc with hl | hr
    · exact (satInstance c).sizeClause cl hl
    · obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hr
      simp⟩

theorem pinInputs_word_iff (c : Circuit (Fin n)) (x : Word) (hx : x.length ≤ n) :
    SAT3Language (pinInputs c x hx).word ↔
      ∃ a : Fin n → Bool, c.eval a = true ∧
        ∀ i : Fin x.length, a ⟨i.val,i.isLt.trans_le hx⟩ = x.get i := by
  rw [sat3_language_encoded]
  constructor
  · rintro ⟨z,hz⟩
    let typed := z ∘ finSumFinEquiv
    have hform : Paper7.DefinitionalCNF.Holds (formula c) typed := by
      change ∀ cl ∈ formula c, Paper7.DefinitionalCNF.clauseValue typed cl = true
      intro cl hc
      let renamed := cl.map renameLiteral
      have hm : renamed ∈ (pinInputs c x hx).clauses :=
        List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨cl,hc,rfl⟩))
      obtain ⟨lit,hl,he⟩ := hz renamed hm
      obtain ⟨l,hl',rfl⟩ := List.mem_map.mp hl
      apply List.any_eq_true.mpr
      refine ⟨l,hl',?_⟩
      change (if l.2 then typed l.1 else !typed l.1) = true
      have heq : typed l.1 = l.2 := beq_iff_eq.mp he
      rw [heq]
      cases l.2 <;> rfl
    let sat := solutionEquiv c ⟨typed,hform⟩
    refine ⟨sat.val,sat.property,fun i => ?_⟩
    let l : Literal (n+c.gates) := ⟨finSumFinEquiv (Sum.inl ⟨i.val,i.isLt.trans_le hx⟩),x.get i⟩
    have hm : [l] ∈ (pinInputs c x hx).clauses :=
      List.mem_append.mpr (Or.inr (List.mem_ofFn.mpr ⟨i,rfl⟩))
    obtain ⟨r,hr,he⟩ := hz [l] hm
    have h : r = l := List.mem_singleton.mp hr
    subst r
    change z l.index = x.get i
    exact beq_iff_eq.mp he
  · rintro ⟨a,ha,hfix⟩
    let sol := (solutionEquiv c).symm ⟨a,ha⟩
    let z := sol.val ∘ finSumFinEquiv.symm
    refine ⟨z,fun cl hc => ?_⟩
    rcases List.mem_append.mp hc with hl | hr
    · obtain ⟨cl',hm,rfl⟩ := List.mem_map.mp hl
      obtain ⟨l,hL,hV⟩ := List.any_eq_true.mp (sol.property cl' hm)
      refine ⟨renameLiteral l,List.mem_map.mpr ⟨l,hL,rfl⟩,?_⟩
      apply beq_iff_eq.mpr
      change sol.val (finSumFinEquiv.symm (finSumFinEquiv l.1)) = l.2
      rw [Equiv.symm_apply_apply]
      cases hb : l.2 <;> simpa [Paper7.DefinitionalCNF.literalValue,hb] using hV
    · obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hr
      refine ⟨_,List.mem_singleton_self _,?_⟩
      apply beq_iff_eq.mpr
      change sol.val (finSumFinEquiv.symm (finSumFinEquiv
        (Sum.inl ⟨i.val,i.isLt.trans_le hx⟩))) = x.get i
      rw [Equiv.symm_apply_apply]
      exact hfix i

theorem pinInputs_clause_bound (c : Circuit (Fin n)) (x : Word) (hx : x.length ≤ n) :
    (pinInputs c x hx).clauses.length ≤ 4*c.gates+1+x.length := by
  change ((satInstance c).clauses ++ List.ofFn _).length ≤ _
  rw [List.length_append,List.length_ofFn]
  exact Nat.add_le_add_right (clause_size c) _

end WidthPaper.VII

#print axioms WidthPaper.VII.pinInputs_word_iff
#print axioms WidthPaper.VII.pinInputs_clause_bound

