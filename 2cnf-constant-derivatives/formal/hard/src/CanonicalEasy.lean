import PositiveLine
import FunctionalBinary

namespace WidthPaper.FinalEmitter

open CNFTrace

/-- Existential acceptability is used only to state the logic of the branch.
The actual parser and graph producer remain executable definitions. -/
def easyCase (p : SAT3) : Option Bool :=
  if [] ∈ normalized p then some false
  else if (normalized p).length ≤ 1 then some true
  else none

theorem easyCase_spec {p : SAT3} {b : Bool} (h : easyCase p = some b) :
    p.yes ↔ b = true := by
  unfold easyCase at h
  split at h
  · rename_i H
    cases h
    simp [empty_clause_no p H]
  · rename_i H
    split at h
    · rename_i hsmall
      cases h
      simp [at_most_one_yes p H hsmall]
    · contradiction

theorem easyCase_none (p : SAT3) : easyCase p = none ↔ live p := by
  unfold easyCase live
  by_cases he : [] ∈ normalized p
  · simp [he]
  · simp [he]
    omega

theorem source_yes (s : SAT3) : (CanonicalTrace.source s).yes ↔ s.yes :=
  (Emitter.canonicalDense_yes (CanonicalTrace.prune s)).trans (normalized_sat s)

theorem canonical_easy_yes (s : SAT3) (zero b : Bool)
    (h : easyCase (CanonicalTrace.source s) = some b) :
    (Emitter.fixedInstance zero b).yes (if zero then 0 else 1) ↔ SAT3Language s.word :=
  (Emitter.fixed_decision zero b).trans
    ((easyCase_spec h).symm.trans ((source_yes s).trans (sat3_language_encoded s).symm))

end WidthPaper.FinalEmitter
