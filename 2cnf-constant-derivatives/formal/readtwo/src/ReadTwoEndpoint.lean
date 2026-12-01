import ReadTwoGenerated
import ReadTwoExecutable

namespace WidthPaper.ReadTwo

def hasReadTwo (x : Raw2CNF) : Bool :=
  let is := incidences x.clauses
  is.all fun i => decide (is.count i ≤ 2)

theorem hasReadTwo_spec (x : Raw2CNF) : hasReadTwo x = true ↔ x.ReadTwo := by
  simp only [hasReadTwo,List.all_eq_true,decide_eq_true_eq]
  constructor
  · intro h i
    change (incidences x.clauses).count i ≤ 2
    by_cases hm : i ∈ incidences x.clauses
    · exact h i hm
    · simp [List.count_eq_zero_of_not_mem hm]
  · exact fun h i _ => h i

def compiledEvents (x : Raw2CNF) : List Event :=
  encodeEvents (Context.empty x.n).loc (rawEvents x)

def rawDecision (x : Raw2CNF) (target : Bool) : Bool :=
  if !target && decide (x.used.card < x.n ∧ 0 < x.budget) then true
  else executableAccept (compiledEvents x) target x.budget

theorem rawDecision_spec (x : Raw2CNF) (target : Bool) (hr : x.ReadTwo) :
    rawDecision x target = true ↔ x.yes (bit target) := by
  unfold rawDecision
  split
  · rename_i yesUnused
    have hu : target = false ∧ x.used.card < x.n ∧ 0 < x.budget := by simpa using yesUnused
    obtain ⟨i,hi⟩ := (x.has_unused_iff).mpr hu.2.1
    rw [hu.1]
    exact ⟨fun _ => x.yes_zero_unused hi hu.2.2,fun _ => rfl⟩
  · rename_i noUnused
    obtain ⟨endState,tr,loc,clauses,used⟩ := rawEvents_verified hr
    rw [executableAccept_spec, compiledEvents, trace_dp_iff tr loc clauses target]
    constructor
    · rintro ⟨S,_,hs,hk,he⟩
      exact ⟨S,hs,hk,he⟩
    · rintro ⟨S,hs,hk,he⟩
      refine ⟨S,?_ ,hs,hk,he⟩
      apply Finset.Subset.trans _ used
      intro i hi
      by_contra no
      have unused := (x.unused_iff_not_used i).mpr no
      cases target with
      | true =>
        exact x.one_certificate_avoids_unused unused (by simpa [bit] using he) hi
      | false =>
        have miss := (x.has_unused_iff).mp ⟨i,unused⟩
        have pos := (Finset.card_pos.mpr hs).trans_le hk
        simp [miss,pos] at noUnused

/-- The exact self-delimiting word language rejects trailing bits and
alternative encodings of fields. Read-two validation scans just the literals. -/
def wordDecision (target : Bool) (w : Word) : Bool :=
  match readRaw2CNF w with
  | some (x,[]) => (x.word == w) && hasReadTwo x && rawDecision x target
  | _ => false

theorem wordDecision_spec (target : Bool) (w : Word) :
    wordDecision target w = true ↔ RawReadTwoLanguage (bit target) w := by
  constructor
  · intro h
    cases e : readRaw2CNF w with
    | none => simp [wordDecision,e] at h
    | some pair =>
      obtain ⟨x,rem⟩ := pair
      cases rem with
      | nil =>
        simp only [wordDecision,e,Bool.and_eq_true,beq_iff_eq] at h
        obtain ⟨⟨hw,hdeg⟩,hd⟩ := h
        have hk := (hasReadTwo_spec x).mp hdeg
        exact ⟨x,hw,hk,(rawDecision_spec x target hk).mp hd⟩
      | cons b bs => simp [wordDecision,e] at h
  · rintro ⟨x,hw,hr,hs⟩
    subst w
    have h := readRaw2CNF_encoded x []
    have hp : readRaw2CNF x.word = some (x,[]) := by simpa using h
    simp [wordDecision,hp,(hasReadTwo_spec x).mpr hr,(rawDecision_spec x target hr).mpr hs]

#print axioms rawDecision_spec
#print axioms wordDecision_spec

end WidthPaper.ReadTwo

