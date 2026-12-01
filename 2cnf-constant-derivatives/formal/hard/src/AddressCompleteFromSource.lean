import AddressSortedFromSource
import AddressPadTable

set_option autoImplicit false

namespace WidthPaper.ReductionComplete.Normalize

open ReadTwo FinalHard.Blocks StackWire

def sourceAddressKeys (s : SAT3) : List Word :=
  (emitterRows s).map (paddedRowKey (sourceAddressWidth s))

def paddedAddressWord (s : SAT3) : Word :=
  taggedRows (extendAddressRows (sourceAddressKeys s))

def paddedAddressMachine : Machine :=
  flatten ((Program.primitive addressRowsMachine).then (.primitive completeAddressRows.machine))

def paddedAddressCost (L : Nat) : Nat :=
  addressRowsCost L+1+padAddressCost (addressRowsCost L)

theorem paddedAddressMachine_runs (s : SAT3) :
    ∃ t ≤ paddedAddressCost s.word.length,
      paddedAddressMachine.Runs (paddedAddressMachine.initial s.word) t (paddedAddressWord s) := by
  obtain ⟨u,hu,rows⟩ := addressRowsMachine_runs s
  obtain ⟨v,hv,pad⟩ := completeAddressRows_runs (sourceAddressKeys s)
  have format : taggedRows (sourceAddressKeys s) = canonicalAddressWord s := by
    simp only [taggedRows,sourceAddressKeys,canonicalAddressWord,codedRowsWord,List.flatMap_map]
  rw [format] at pad hv
  have whole := Program.Runs.then (.primitive rows) (.primitive pad)
  obtain ⟨t,ht,done⟩ := flatten_runs whole
  obtain ⟨st,run,eq⟩ := primitive_frame rows
  have l := grow_on_bank run 1
  change (st 1).length ≤ ((addressRowsMachine.initial s.word).stack 1).length+u at l
  rw [eq,show (addressRowsMachine.initial s.word).stack 1 = [] from rfl,List.length_nil,Nat.zero_add] at l
  have len := l.trans hu
  have bound : padAddressCost (canonicalAddressWord s).length ≤ padAddressCost (addressRowsCost s.word.length) := by
    unfold padAddressCost
    gcongr
  exact ⟨t,by unfold paddedAddressCost; omega,done⟩

/-- On a nonempty table, a physical address selects the key of exactly
the row examined by the normative gate scheduler, including its suffix. -/
theorem paddedAddress_at (s : SAT3) (h : 0 < (CNFTrace.normalized (CanonicalTrace.source s)).length)
    (j : Fin (2^CNFTrace.addressWidth (CanonicalTrace.source s))) :
    (extendAddressRows (sourceAddressKeys s))[j.val]? =
      some (paddedRowKey (sourceAddressWidth s)
        (((CNFTrace.normalized (CanonicalTrace.source s)).get
          (CNFTrace.rowIndex (CanonicalTrace.source s) h j)).map rankedProjection)) := by
  let raw := CNFTrace.normalized (CanonicalTrace.source s)
  let enc := fun (c : List (Literal (CanonicalTrace.source s).n)) =>
    paddedRowKey (sourceAddressWidth s) (c.map rankedProjection)
  let keys := sourceAddressKeys s
  let n := raw.length
  have format : keys = raw.map enc := by simp only [keys,sourceAddressKeys,emitterRows,raw,List.map_map,enc,Function.comp_def]
  have kn : keys.length = n := by rw [format,List.length_map]
  have bound : j.val < 2^Nat.clog 2 n := j.isLt
  change (keys++List.replicate (2^Nat.clog 2 keys.length-keys.length) (keys.getLastD []))[j.val]? =
    some (enc (raw.get (CNFTrace.rowIndex (CanonicalTrace.source s) h j)))
  by_cases early : j.val < n
  · have limit : j.val < keys.length := by omega
    rw [List.getElem?_append_left limit,format]
    have index : (CNFTrace.rowIndex (CanonicalTrace.source s) h j).val = j.val := by
      change min j.val (n-1) = j.val
      exact Nat.min_eq_left (by omega)
    rw [List.getElem?_map,List.getElem?_eq_getElem early]
    simp only [Option.map_some,List.get_eq_getElem,index]
  · have start : keys.length ≤ j.val := by omega
    have limit : j.val-n < 2^Nat.clog 2 n-n := by omega
    rw [List.getElem?_append_right start,kn,List.getElem?_replicate_of_lt limit]
    have index : (CNFTrace.rowIndex (CanonicalTrace.source s) h j).val = n-1 := by
      change min j.val (n-1) = n-1
      exact Nat.min_eq_right (by omega)
    have z : n-1 < keys.length := by change 0 < n at h; omega
    have latest : keys.getLastD [] = keys[n-1] := by
      rw [List.getLastD_eq_getLast?,List.getLast?_eq_getElem?,show keys.length-1 = n-1 by rw [kn],
        List.getElem?_eq_getElem z]
      rfl
    rw [latest,show keys[n-1] = enc (raw.get (CNFTrace.rowIndex (CanonicalTrace.source s) h j)) by
      have q : keys[n-1]? = some (enc (raw.get (CNFTrace.rowIndex (CanonicalTrace.source s) h j))) := by
        have lim : n-1 < raw.length := by change n-1 < n; change 0 < n at h; omega
        rw [format,List.getElem?_map,List.getElem?_eq_getElem lim]
        simp only [List.get_eq_getElem,Option.map_some,index]
      rw [List.getElem?_eq_getElem z] at q
      exact Option.some.inj q]

#print axioms paddedAddressMachine_runs
#print axioms paddedAddress_at

end WidthPaper.ReductionComplete.Normalize

