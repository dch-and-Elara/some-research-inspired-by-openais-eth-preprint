import CircuitSATWord

namespace WidthPaper.FromVerifier

open Paper7 DefinitionalCNF WidthPaper.FromCircuit WidthPaper.Emitter

def convertNumbered {n : Nat} (f : CNF (Fin n)) (hw : ∀ cl ∈ f, cl.length ≤ 3) : SAT3 where
  n := n
  clauses := f.map (List.map (fun l => (⟨l.1,l.2⟩ : WidthPaper.Literal n)))
  sizeClause := by
    intro _ hc
    obtain ⟨cl,hm,rfl⟩ := List.mem_map.mp hc
    simpa using hw cl hm

theorem numbered_yes {n : Nat} (f : CNF (Fin n)) (hw : ∀ cl ∈ f, cl.length ≤ 3) :
    SAT3Language (convertNumbered f hw).word ↔ ∃ a, Holds f a := by
  rw [sat3_language_encoded]
  apply exists_congr
  intro a
  have agrees (l : Fin n × Bool) :
      (WidthPaper.Literal.mk l.1 l.2).eval a = literalValue a l := by
    rcases l with ⟨i,s⟩
    cases s <;> cases h : a i <;> simp [WidthPaper.Literal.eval,literalValue,h]
  constructor
  · intro hh cl hc
    obtain ⟨_,hm,ht⟩ := hh _ (List.mem_map.mpr ⟨cl,hc,rfl⟩)
    obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hm
    exact List.any_eq_true.mpr ⟨l,hl,(agrees l) ▸ ht⟩
  · intro hh cl hc
    obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hc
    obtain ⟨l,hl,ht⟩ := List.any_eq_true.mp (hh d hd)
    exact ⟨_,List.mem_map.mpr ⟨l,hl,rfl⟩,(agrees l).trans ht⟩

/-- Bit lengths and the serializer running time for any explicitly numbered
width-three formula family of polynomial size. -/
theorem uniform_numbered {I : Type} (length : I → Nat) (L : I → Prop)
    (vars : I → Nat) (clauses : (x : I) → CNF (Fin (vars x))) (a b : Nat)
    (hs : ∀ x, (L x ↔ ∃ z, Holds (clauses x) z) ∧
      vars x + (clauses x).length ≤ a*(length x+1)^b ∧
      (∀ cl ∈ clauses x, cl.length ≤ 3)) :
    ∃ family : I → SAT3, ∃ C d : Nat, ∀ x,
      (L x ↔ SAT3Language (family x).word) ∧
      (family x).word.length ≤ C*(length x+1)^d ∧
      ∃ t ≤ C*(length x+1)^d, (WidthPaper.Program.primitive serializer).Runs
          (fieldsWire (satFields (family x))) t (family x).word := by
  let F (x : I) := convertNumbered (clauses x) (hs x).2.2
  refine ⟨F,200*(a+4)^2,2*b,?_⟩
  intro x
  obtain ⟨truth,size,_⟩ := hs x
  refine ⟨truth.trans (numbered_yes _ _).symm,?_⟩
  let U := (F x).n + (F x).clauses.length + 3
  have upper : (F x).n + (F x).clauses.length ≤ a*(length x+1)^b := by
    simpa [F,convertNumbered] using size
  have base : 1 ≤ (length x+1)^b := Nat.one_le_pow _ _ (by omega)
  have ub : U+1 ≤ (a+4)*(length x+1)^b := by
    dsimp only [U]; rw [Nat.add_mul]; omega
  have squares := Nat.pow_le_pow_left ub 2
  have envelope : 200*(U+1)^2 ≤ 200*(a+4)^2*(length x+1)^(2*b) := by
    rw [mul_pow, ← pow_mul] at squares
    rw [Nat.mul_comm 2 b, Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ squares
  have bitlen := sat_word_bound (F x) U (by dsimp [U]; omega)
    (by dsimp [U]; omega) (by dsimp [U]; omega)
  have coarse : 6*(F x).word.length+2 ≤ 200*(U+1)^2 := by
    nlinarith only [bitlen, Nat.zero_le U, Nat.zero_le (U^2)]
  obtain ⟨t,ht,hr⟩ := encode_run (F x)
  exact ⟨(by omega : (F x).word.length ≤ 6*(F x).word.length+2) |>.trans
    (coarse.trans envelope),⟨t,ht.trans (coarse.trans envelope),hr⟩⟩

#print axioms numbered_yes
#print axioms uniform_numbered
end WidthPaper.FromVerifier
