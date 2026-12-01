import GateLayout

open Finset
namespace WidthPaper.FinalEmitter

/-- A live-set cutoff can be checked against actual clause occurrences
without looking at a SAT assignment. -/
theorem cutoff_live {I C : Type} [Fintype I] [Fintype C] [DecidableEq I]
    (clause : C → CNFCompiler.Clause I) (row : C ≃ Fin (Fintype.card C))
    (wire : I ≃ Fin n) (v : I) (j : Fin (Fintype.card C+n)) :
    v ∈ gateLive clause row wire j ↔
      ∃ lo hi, lo ∈ gateUses clause row wire v ∧
        hi ∈ gateUses clause row wire v ∧ lo ≤ j ∧ j ≤ hi := by
  simp only [gateLive,mem_filter,mem_univ,true_and]
  constructor
  · intro h
    exact ⟨_,_,min'_mem _ _,max'_mem _ _,h.1,h.2⟩
  · rintro ⟨lo,hi,hlo,hhi,h1,h2⟩
    exact ⟨(min'_le _ _ hlo).trans h1,h2.trans (le_max' _ _ hhi)⟩

end WidthPaper.FinalEmitter
