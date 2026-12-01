import AddressClassify
import AddressSortedFromSource

set_option autoImplicit false

namespace WidthPaper.ReductionComplete.Normalize

open ReadTwo FinalHard.Blocks StackWire

def specificationCase (s : SAT3) : AddressCase :=
  let rows := CNFTrace.normalized (CanonicalTrace.source s)
  if [] ∈ rows then .emptyClause else if rows.length ≤ 1 then .triviallyYes else .useSchedule

private theorem caseByRows (rows : List (List RankedLiteral))
    (ordered : rows.Pairwise (fun c d => rankedRowLT c d = true)) :
    addressingCase rows =
      if [] ∈ rows then .emptyClause else if rows.length ≤ 1 then .triviallyYes else .useSchedule := by
  cases rows with
  | nil => rfl
  | cons c cs =>
    cases c with
    | nil => simp [addressingCase]
    | cons l ls =>
      have no : [] ∉ (l::ls)::cs := by
        intro h
        rcases List.mem_cons.mp h with same | tail
        · cases same
        · have bad : rankedRowLT (l::ls) [] = true := (List.pairwise_cons.mp ordered).1 [] tail
          contradiction
      cases cs <;> simp [addressingCase,no]

theorem specificationCase_exact (s : SAT3) : addressingCase (emitterRows s) = specificationCase s := by
  rw [caseByRows _ (emitterRows_sorted s)]
  have mem : [] ∈ emitterRows s ↔ [] ∈ CNFTrace.normalized (CanonicalTrace.source s) := by
    unfold emitterRows
    simp only [List.mem_map]
    constructor
    · rintro ⟨c,h,eq⟩
      cases c with
      | nil => exact h
      | cons x xs => cases eq
    · intro h
      exact ⟨[],h,rfl⟩
  have len : (emitterRows s).length = (CNFTrace.normalized (CanonicalTrace.source s)).length := List.length_map _
  simp only [specificationCase,mem,len]

theorem specificationCase_degenerate (s : SAT3) :
    (specificationCase s = .triviallyYes → s.yes) ∧
    (specificationCase s = .emptyClause → ¬ s.yes) := by
  let p := CanonicalTrace.source s
  have sat : p.yes ↔ s.yes :=
    (sat3_language_encoded p).symm.trans ((CanonicalTrace.source_word s).trans (sat3_language_encoded s))
  constructor
  · intro h
    unfold specificationCase at h
    change (if [] ∈ CNFTrace.normalized p then AddressCase.emptyClause
      else if (CNFTrace.normalized p).length ≤ 1 then AddressCase.triviallyYes else AddressCase.useSchedule) =
        AddressCase.triviallyYes at h
    split at h
    · contradiction
    · rename_i no
      split at h
      · rename_i small
        exact sat.mp (CNFTrace.at_most_one_yes p no small)
      · contradiction
  · intro h
    unfold specificationCase at h
    change (if [] ∈ CNFTrace.normalized p then AddressCase.emptyClause
      else if (CNFTrace.normalized p).length ≤ 1 then AddressCase.triviallyYes else AddressCase.useSchedule) =
        AddressCase.emptyClause at h
    split at h
    · rename_i empty
      exact fun yes => CNFTrace.empty_clause_no p empty (sat.mpr yes)
    · split at h <;> contradiction




def classifySourceMachine : Machine :=
  flatten ((Program.primitive addressRowsMachine).then (.primitive classifyAddressTable.machine))

theorem classifySourceMachine_runs (s : SAT3) :
    ∃ t ≤ 4*addressRowsCost s.word.length+13,
      classifySourceMachine.Runs (classifySourceMachine.initial s.word) t
        (caseWord (specificationCase s)) := by
  obtain ⟨u,hu,rows⟩ := addressRowsMachine_runs s
  obtain ⟨v,hv,branch⟩ := classifyAddressTable_runs (sourceAddressWidth s) (emitterRows s)
  change v ≤ 3*(canonicalAddressWord s).length+12 at hv
  change classifyAddressTable.machine.Runs (classifyAddressTable.machine.initial (canonicalAddressWord s))
    v (caseWord (addressingCase (emitterRows s))) at branch
  rw [specificationCase_exact] at branch
  have all := Program.Runs.then (.primitive rows) (.primitive branch)
  obtain ⟨t,ht,run⟩ := flatten_runs all
  obtain ⟨st,p,eq⟩ := primitive_frame rows
  have l := grow_on_bank p 1
  change (st 1).length ≤ ((addressRowsMachine.initial s.word).stack 1).length+u at l
  rw [eq,show (addressRowsMachine.initial s.word).stack 1 = [] from rfl,List.length_nil,Nat.zero_add] at l
  exact ⟨t,by omega,run⟩

#print axioms specificationCase_exact
#print axioms specificationCase_degenerate


#print axioms classifySourceMachine_runs

end WidthPaper.ReductionComplete.Normalize

