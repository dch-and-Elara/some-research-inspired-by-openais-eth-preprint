import ProgramComplexity
import GateSATBridge
import Endpoints

namespace WidthPaper

/-- Interfaces exactly the bounded verifier execution and the real encoded
gate-clauses word. Existence of this compiler for every verifier is the
remaining Cook--Levin implementation obligation. -/
structure VerifierCircuitCompiler (verifier : Program) (C d : Nat) where
  inputs : Word → Nat
  gatesCount : Word → Nat
  gates : (w : Word) → CNFCompiler.Netlist (Fin (inputs w)) (gatesCount w)
  output : (w : Word) → Fin (inputs w) ⊕ Fin (gatesCount w)
  numbering : (w : Word) →
    (Fin (inputs w) ⊕ Fin (gatesCount w)) ≃ Fin (inputs w + gatesCount w)
  trace_iff : ∀ w, (∃ a, Sum.elim a (CNFCompiler.trace (gates w) a) (output w) = true) ↔
    ∃ witness : Word, witness.length ≤ C * (w.length + 2)^d ∧
      ∃ steps ≤ C * ((pairWord w witness).length + 2)^d,
        verifier.Runs (pairWord w witness) steps [true]
  emitter : Program
  degree : Nat
  emits : ∀ w, ∃ steps ≤ (w.length+2)^degree,
    emitter.Runs w steps (netlistSAT3 (numbering w) (gates w) (output w)).word

theorem sat3_hard_of_verifier_circuits
    (gen : ∀ (v : Program) (C d : Nat), Nonempty (VerifierCircuitCompiler v C d)) :
    SAT3PolytimeHard := by
  intro L hL
  obtain ⟨v,C,d,hV⟩ := hL
  obtain ⟨g⟩ := gen v C d
  let f (w : Word) : Word := (netlistSAT3 (g.numbering w) (g.gates w) (g.output w)).word
  refine ⟨g.emitter,f,g.degree,g.emits,?_⟩
  intro w
  exact (hV w).trans ((g.trace_iff w).symm.trans (netlistSAT3_iff _ _ _).symm)

/-- The exact size of the machine output controls the solver's binary input
size. This bound is licensed by a run, with no separate encoding-size oracle. -/
theorem run_word_length_bound {p : Program} {input output : Word} {time d : Nat}
    (h : p.Runs input time output) (ht : time ≤ (input.length+2)^d) :
    output.length+2 ≤ (input.length+2)^(d+2) := by
  let base := input.length+2
  have hb : 2 ≤ base := by simp [base]
  have hout : output.length ≤ base^d := h.output_length_le.trans ht
  change output.length+2 ≤ base^(d+2)
  rw [pow_add,pow_two]
  have hb₂ : 3 ≤ base * base := by
    have hh := Nat.mul_le_mul hb hb
    omega
  have hp : 1 ≤ base^d := Nat.pow_pos (by omega)
  have hh := Nat.mul_le_mul_left (base^d) hb₂
  omega

/-- Glue the raw SAT-word emitter run to the fixed-model solver. The inputs
here explicitly account for invalid words, since the source language ranges
over every binary word. -/
theorem emitted_sat_subexp {target : ZMod 2} {promise : PathInstance → Prop}
    (emit solver : Program) (instanceOf : Word → PathInstance)
    (D W C d : Nat) (a : Nat → Nat) (hW : 0 < W) (ha : Sublinear a)
    (hrun : ∀ w, ∃ steps ≤ (w.length+2)^D, emit.Runs w steps (instanceOf w).word)
    (hwidth : ∀ w, (instanceOf w).width ≤ W * Nat.log 2 (w.length+2))
    (hpath : ∀ w, (instanceOf w).ValidPath)
    (hpromise : ∀ w, promise (instanceOf w))
    (hsem : ∀ w, (instanceOf w).yes target ↔ SAT3Language w)
    (hsolve : SolvesTarget solver target promise a C d) :
    SUBEXP SAT3Language := by
  intro k hk
  obtain ⟨N,hN⟩ := exponentEnvelope_subpolynomial a W hW ha k hk
  refine ⟨.then emit solver,exponentEnvelope a W,C+2,D+(D+2)*d,N,hN,?_⟩
  intro w
  obtain ⟨s,hs,he⟩ := hrun w
  obtain ⟨bit,hbit,t,ht,hst⟩ := hsolve (instanceOf w) (hpath w) (hpromise w)
  refine ⟨bit,(hbit.trans (hsem w)),s+1+t,?_,.then he hst⟩
  have hlen := run_word_length_bound he hs
  have htot := ht.trans (encoded_solver_bound a (C := C) (d := d) _ hlen (hwidth w))
  exact (Nat.add_le_add (Nat.add_le_add_right hs 1) htot).trans
    (add_pipeline_bounds (w.length+2) D ((D+2)*d) C _ (by omega))

/-- Closing implication for either target and either promised family.
The actual transducer, its interpretation, its width proof and the
standard completeness bridge appear as explicit arguments. -/
theorem no_fast_solver_for_emitted_route (hnp : NPNotSubsetSUBEXP) (hSAT : SAT3PolytimeHard)
    {target : ZMod 2} {promise : PathInstance → Prop}
    (emit solver : Program) (instanceOf : Word → PathInstance)
    (D W C d : Nat) (a : Nat → Nat) (hW : 0 < W) (ha : Sublinear a)
    (hrun : ∀ w, ∃ steps ≤ (w.length+2)^D, emit.Runs w steps (instanceOf w).word)
    (hwidth : ∀ w, (instanceOf w).width ≤ W * Nat.log 2 (w.length+2))
    (hpath : ∀ w, (instanceOf w).ValidPath)
    (hpromise : ∀ w, promise (instanceOf w))
    (hsem : ∀ w, (instanceOf w).yes target ↔ SAT3Language w) :
    ¬ SolvesTarget solver target promise a C d := by
  intro hsolve
  exact sat3_not_subexp hnp hSAT
    (emitted_sat_subexp emit solver instanceOf D W C d a hW ha hrun hwidth hpath hpromise hsem hsolve)

end WidthPaper
