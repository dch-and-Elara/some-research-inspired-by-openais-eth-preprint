import ComplexityEndpoint
import BinarySAT

namespace WidthPaper

/-- Pull a family of subexponential decision runs back along a uniform polynomial
transducer. The decision machine only has to work on values emitted by the transducer. -/
theorem subexp_of_generated_inputs {I : Type} {L : Word → Prop}
    (code : I → Word) (source : Word → I) (answer : I → Prop)
    (build : Program) (D : ℕ)
    (emit : build.Computes (fun x => code (source x)) (fun x => (x.length + 2)^D))
    (correct : ∀ x, L x ↔ answer (source x))
    (decideOnImages : ∀ k : ℕ, 0 < k →
      ∃ p : Program, ∃ e : ℕ → ℕ, ∃ C d N : ℕ,
        (∀ n, N ≤ n → (e n)^k ≤ n) ∧
        ∀ i : I, ∃ bit : Bool, (bit = true ↔ answer i) ∧
          ∃ t ≤ C * ((code i).length+2)^d * 2^(e (code i).length),
            p.Runs (code i) t [bit]) : SUBEXP L := by
  intro k hk
  obtain ⟨p,e,C,d,N,he,hp⟩ :=
    decideOnImages (k*(2*D+1)) (Nat.mul_pos hk (by omega))
  obtain ⟨T,hT⟩ := lengthEnvelope_power he
  refine ⟨.then build p,lengthEnvelope e D,C+2,D+(D+2)*d,T,hT,?_⟩
  intro x
  obtain ⟨s,hs,hr⟩ := emit x
  obtain ⟨b,hb,t,ht,hr'⟩ := hp (source x)
  refine ⟨b,hb.trans (correct x).symm,s+1+t,?_,.then hr hr'⟩
  have hlen := run_word_length_bound hr hs
  have hexp := le_lengthEnvelope (e:=e) (hr.output_length_le.trans hs)
  have htime : t ≤ C*(x.length+2)^((D+2)*d)*2^(lengthEnvelope e D x.length) := by
    apply ht.trans
    rw [pow_mul]
    exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hlen d))
      (Nat.pow_le_pow_right (by decide) hexp)
  exact (Nat.add_le_add (Nat.add_le_add_right hs 1) htime).trans
    (add_pipeline_bounds _ D ((D+2)*d) C _ (by omega))

/-- Compose a raw language-to-SAT emitter with a SAT-to-path emitter and a
promised solver. Both time premises start with the preceding actual output
word. No constraint on the behaviour of the middle program off the SAT encoding. -/
theorem subexp_of_two_measured_reductions {L : Word → Prop}
    (sat : Word → SAT3) (first : Program) (D₁ : ℕ)
    (run₁ : first.Computes (fun x => (sat x).word) (fun x => (x.length+2)^D₁))
    (correct₁ : ∀ x, L x ↔ (sat x).yes)
    {c : ZMod 2} {promise : PathInstance → Prop}
    (out : SAT3 → PathInstance) (second solver : Program) (D₂ W C d : ℕ)
    (a : ℕ → ℕ) (hW : 0 < W) (ha : Sublinear a)
    (run₂ : ∀ s : SAT3, ∃ t ≤ (s.word.length+2)^D₂, second.Runs s.word t (out s).word)
    (width : ∀ s, (out s).width ≤ W * Nat.log 2 (s.word.length+2))
    (valid : ∀ s, (out s).ValidPath) (family : ∀ s, promise (out s))
    (correct₂ : ∀ s, (out s).yes c ↔ s.yes)
    (solves : SolvesTarget solver c promise a C d) : SUBEXP L := by
  apply subexp_of_generated_inputs SAT3.word sat SAT3.yes first D₁ run₁ correct₁
  intro k hk
  obtain ⟨N,hN⟩ := exponentEnvelope_subpolynomial a W hW ha k hk
  refine ⟨.then second solver,exponentEnvelope a W,C+2,D₂+(D₂+2)*d,N,hN,?_⟩
  intro s
  obtain ⟨t,ht,hgen⟩ := run₂ s
  obtain ⟨b,hb,u,hu,hrun⟩ := solves (out s) (valid s) (family s)
  refine ⟨b,hb.trans (correct₂ s),t+1+u,?_,.then hgen hrun⟩
  have hlen := run_word_length_bound hgen ht
  have hcost := hu.trans (encoded_solver_bound a (C:=C) (d:=d) _ hlen (width s))
  exact (Nat.add_le_add (Nat.add_le_add_right ht 1) hcost).trans
    (add_pipeline_bounds _ D₂ ((D₂+2)*d) C _ (by omega))

#print axioms subexp_of_generated_inputs
#print axioms subexp_of_two_measured_reductions

end WidthPaper
