import BinarySAT
import GateCNF

namespace WidthPaper

theorem gate_input_count {V : Type} [DecidableEq V] (g : CNFCompiler.Gate V) :
    g.scope.card ≤ 2 := by
  cases g with
  | const b => simp [CNFCompiler.Gate.scope]
  | not v => simp [CNFCompiler.Gate.scope]
  | and v w => exact Finset.card_le_two
  | xor v w => exact Finset.card_le_two

theorem gate_clause_width {I : Type} [DecidableEq I] {m : Nat}
    (gates : CNFCompiler.Netlist I m) (out : I ⊕ Fin m)
    (c : CNFCompiler.GateClauseIndex gates) :
    (CNFCompiler.gateCNF gates out c).card ≤ 3 := by
  classical
  cases c with
  | inr _ => simp [CNFCompiler.gateCNF]
  | inl row =>
    obtain ⟨j,r⟩ := row
    rw [CNFCompiler.gateCNF, CNFCompiler.rowClause]
    have hb : (Finset.univ : Finset {v // v ∈ (gates j).scope}).card ≤ 2 := by
      simpa only [Finset.card_univ,Fintype.card_coe] using gate_input_count (gates j)
    have hm := Finset.card_image_le
      (s := (Finset.univ : Finset {v // v ∈ (gates j).scope}))
      (f := fun v => (CNFCompiler.liftWire j v.1, !r v))
    exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ (hm.trans hb))

noncomputable def enumeratedCNF {V C : Type} [Fintype C] {n : Nat}
    (number : V ≃ Fin n) (clauses : C → CNFCompiler.Clause V)
    (hwidth : ∀ j, (clauses j).card ≤ 3) : SAT3 := by
  classical
  let lits := fun j => (clauses j).toList.map (fun l => (⟨number l.1,l.2⟩ : Literal n))
  refine ⟨n, (Finset.univ : Finset C).toList.map lits, ?_⟩
  intro c hc
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp hc
  simpa [lits] using hwidth j

theorem enumeratedCNF_yes {V C : Type} [Fintype C] {n : Nat}
    (number : V ≃ Fin n) (clauses : C → CNFCompiler.Clause V) (hw : ∀ j, (clauses j).card ≤ 3) :
    (enumeratedCNF number clauses hw).yes ↔ ∃ w : V → Bool, CNFCompiler.CNFHolds w clauses := by
  classical
  constructor
  · rintro ⟨a,ha⟩
    refine ⟨a ∘ number,fun j => ?_⟩
    have hm :
        (clauses j).toList.map (fun l => (⟨number l.1,l.2⟩ : Literal n)) ∈
          (enumeratedCNF number clauses hw).clauses :=
      List.mem_map.mpr ⟨j,by simp,rfl⟩
    obtain ⟨l,hl,ht⟩ := ha _ hm
    obtain ⟨l',hl',rfl⟩ := List.mem_map.mp hl
    exact ⟨l',Finset.mem_toList.mp hl',ht⟩
  · rintro ⟨a,ha⟩
    refine ⟨a ∘ number.symm,fun c hc => ?_⟩
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hc
    obtain ⟨l,hl,ht⟩ := ha j
    refine ⟨⟨number l.1,l.2⟩,List.mem_map.mpr ⟨l,Finset.mem_toList.mpr hl,rfl⟩,?_⟩
    simpa [Literal.eval, CNFCompiler.litValue] using ht

/-- The actual width-three gate clauses and final unit constraint, encoded
with the binary language's specified numeral, literal and list words. -/
noncomputable def netlistSAT3 {I : Type} [Fintype I] [DecidableEq I] {m n : Nat}
    (number : (I ⊕ Fin m) ≃ Fin n)
    (gates : CNFCompiler.Netlist I m) (out : I ⊕ Fin m) : SAT3 :=
  enumeratedCNF number (CNFCompiler.gateCNF gates out) (gate_clause_width gates out)

theorem netlistSAT3_iff {I : Type} [Fintype I] [DecidableEq I] {m n : Nat}
    (number : (I ⊕ Fin m) ≃ Fin n)
    (gates : CNFCompiler.Netlist I m) (out : I ⊕ Fin m) :
    SAT3Language (netlistSAT3 number gates out).word ↔
      ∃ a : I → Bool, Sum.elim a (CNFCompiler.trace gates a) out = true := by
  rw [sat3_language_encoded, netlistSAT3, enumeratedCNF_yes]
  constructor
  · rintro ⟨w,h⟩
    obtain ⟨hc,ho⟩ := (CNFCompiler.gateCNF_iff gates out w).mp h
    let a : I → Bool := w ∘ Sum.inl
    let z : Fin m → Bool := w ∘ Sum.inr
    have he : Sum.elim a z = w := by funext x; cases x <;> rfl
    have htrace := CNFCompiler.trace_unique gates a z (he ▸ hc)
    refine ⟨a,?_⟩
    rw [← htrace,he]
    exact ho
  · rintro ⟨a,h⟩
    exact ⟨_,(CNFCompiler.gateCNF_iff gates out _).mpr ⟨CNFCompiler.trace_consistent _ _,h⟩⟩

end WidthPaper
