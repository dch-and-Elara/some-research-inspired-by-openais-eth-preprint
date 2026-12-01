import ScheduleTransport

set_option autoImplicit false

namespace WidthPaper.ReductionComplete.Normalize

open FinalHard.Blocks StackWire

/-- Prepend the word from a bank in the old group to a bank in the new
group, leaving the source and the initially empty temporary bank intact. -/
def pullBank {d k : Nat} (source : Bank d) (target scratch : Bank k) : Block (d+k+2) :=
  copyForward (firstBanks d k source) (nextBanks d k target) (nextBanks d k scratch)

theorem pullBank_runs {d k : Nat} (source : Bank d) (target scratch : Bank k)
    (apart : target ≠ scratch) (s : Store d) (q : Store k) (empty : q scratch = []) :
    (pullBank source target scratch).Run (twoStores s q) (6*(s source).length+2)
      (twoStores s (put q target (s source++q target))) := by
  let l := firstBanks d k
  let r := nextBanks d k
  have b := copyForward_runs (l source) (r target) (r scratch)
    (bank_groups_disjoint _ _) (bank_groups_disjoint _ _) (fun h => apart (r.injective h))
    (twoStores s q) ((twoStores_right s q scratch).trans empty)
  simpa only [l,r,twoStores_left,twoStores_right,twoStores_put_next] using b

#print axioms pullBank_runs

end WidthPaper.ReductionComplete.Normalize
