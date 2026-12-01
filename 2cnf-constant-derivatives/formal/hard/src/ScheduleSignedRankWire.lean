import ScheduleSignedPrefix

set_option autoImplicit false

namespace WidthPaper.ReductionComplete.Normalize

open FinalHard.Blocks StackWire ReadTwo

open private WidthPaper.ReductionComplete.Normalize.signedOldRows from ScheduleSignedPrefix

private abbrev oldRows := WidthPaper.ReductionComplete.Normalize.signedOldRows

/-- Compute the port rank before an actual edge in the supplied host
order. On a loopless graph, the first visit to the current edge
does not affect the rank of its other endpoint. -/
theorem signedPortRank_runs (E : List (Nat × Nat)) (j : Fin E.length) (side : Bool) (M : Nat)
    (loopless : ∀ e ∈ E, e.1 ≠ e.2)
    (bounded : ∀ e ∈ E, e.1 ≤ M ∧ e.2 ≤ M) :
    let v := if side then E[j].2 else E[j].1
    ∃ t ≤ (36*M+170)*j.val+1,
      countDegreePrefix.Run (prefixDegreeStore (numericCNFWire (oldRows E)) v 0 j.val) t
        (prefixDegreeStore (numericCNFWire ((oldRows E).drop j.val)) v
          (SignedLift.rankAt E j side) 0) := by
  dsimp only
  let v := if side then E[j].2 else E[j].1
  let F := oldRows E
  have lengthF : F.length = E.length := List.length_map _
  have bounds : ∀ r ∈ F, ∀ l ∈ r, l.1 ≤ M := by
    intro r hr l hl
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hr
    have h := bounded e he
    rcases List.mem_cons.mp hl with a | a
    · subst l
      exact h.1
    · rcases List.mem_cons.mp a with b | b
      · subst l
        exact h.2
      · exact (List.not_mem_nil b).elim
  have short : ∀ r ∈ F, r.length ≤ 3 := by
    intro r hr
    obtain ⟨e,_,rfl⟩ := List.mem_map.mp hr
    exact (show 2 ≤ 3 by decide)
  have cap : v ≤ M := by
    have h := bounded E[j] (List.getElem_mem j.isLt)
    by_cases e : side = true
    · simpa only [v,e,if_true] using h.2
    · simpa only [v,e,if_false] using h.1
  have lim : j.val ≤ F.length := by rw [lengthF]; exact j.isLt.le
  obtain ⟨t,ht,run⟩ := countDegreePrefix_runs F v M 0 j.val short bounds cap
  rw [Nat.min_eq_left lim] at ht
  rw [Nat.zero_add,Nat.sub_eq_zero_of_le lim,signedRankPrefix_exact E j side loopless] at run
  exact ⟨t,ht,run⟩

#print axioms signedPortRank_runs

end WidthPaper.ReductionComplete.Normalize

