import LiveCut
import CompilerBags

open Finset
namespace WidthPaper.FinalEmitter

/-- For the exact same gate rows and host order, any separately proved
live-wire bound gives the corresponding interval-bag bound. -/
theorem gateLine_width_of_live {I C : Type} [Fintype I] [Fintype C] [DecidableEq I]
    (clause : C → CNFCompiler.Clause I) (row : C ≃ Fin (Fintype.card C))
    (wire : I ≃ Fin n) {q : Nat}
    (h : ∀ j, (gateLive clause row wire j).card ≤ q) :
    ∀ j, ((gateLine clause row wire).bags j).card ≤ 3*q+3 := by
  intro j
  have inj : Function.Injective (clauseHost (n := n) row) := by
    intro a b he
    exact row.injective (Fin.ext (congrArg (fun t : Fin (Fintype.card C+n) => t.val) he))
  change (CNFLayout.compilerBags (gateLive clause row wire) (clauseHost (n := n) row) j).card ≤ _
  have hm := CNFLayout.compiler_bags_card (gateLive clause row wire) (clauseHost (n := n) row) inj j
  exact hm.trans (by have := h j; omega)

end WidthPaper.FinalEmitter
