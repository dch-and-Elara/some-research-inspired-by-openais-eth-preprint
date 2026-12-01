import AddressMembershipSource

set_option autoImplicit false

namespace WidthPaper.ReductionComplete.Normalize

open ReadTwo

theorem paddedRankedSourceRows_length (s : SAT3) :
    (paddedRankedSourceRows s).length = 2^CNFTrace.addressWidth (CanonicalTrace.source s) := by
  let n := (emitterRows s).length
  have hn : n = (CNFTrace.normalized (CanonicalTrace.source s)).length := List.length_map _
  have ge : n ≤ 2^Nat.clog 2 n := Nat.le_pow_clog (by decide) n
  change ((emitterRows s)++List.replicate (2^Nat.clog 2 n-n) ((emitterRows s).getLastD [])).length =
    2^Nat.clog 2 (CNFTrace.normalized (CanonicalTrace.source s)).length
  rw [← hn,List.length_append,List.length_replicate]
  change n+(2^Nat.clog 2 n-n) = 2^Nat.clog 2 n
  omega

theorem paddedRankedSourceRows_at (s : SAT3) (h : 0 < (CNFTrace.normalized (CanonicalTrace.source s)).length)
    (j : Fin (2^CNFTrace.addressWidth (CanonicalTrace.source s))) :
    (paddedRankedSourceRows s)[j.val]? =
      some (((CNFTrace.normalized (CanonicalTrace.source s)).get
        (CNFTrace.rowIndex (CanonicalTrace.source s) h j)).map rankedProjection) := by
  let p := CanonicalTrace.source s
  let rows := CNFTrace.normalized p
  let xs := emitterRows s
  let n := rows.length
  have hn : xs.length = n := List.length_map _
  have stop : j.val < 2^Nat.clog 2 n := j.isLt
  change (xs++List.replicate (2^Nat.clog 2 xs.length-xs.length) (xs.getLastD []))[j.val]? =
    some ((rows.get (CNFTrace.rowIndex p h j)).map rankedProjection)
  by_cases h' : j.val < n
  · have left : j.val < xs.length := by omega
    have row : (CNFTrace.rowIndex p h j).val = j.val := by
      change min j.val (n-1) = j.val
      exact Nat.min_eq_left (by omega)
    rw [List.getElem?_append_left left,show xs = rows.map (List.map rankedProjection) from rfl,
      List.getElem?_map,List.getElem?_eq_getElem h']
    simp only [Option.map_some,List.get_eq_getElem,row]
  · have right : xs.length ≤ j.val := by omega
    have row : (CNFTrace.rowIndex p h j).val = n-1 := by
      change min j.val (n-1) = n-1
      exact Nat.min_eq_right (by omega)
    have range : j.val-n < 2^Nat.clog 2 n-n := by omega
    have latest : n-1 < rows.length := by change 0 < n at h; change n-1 < n; omega
    rw [List.getElem?_append_right right,hn,List.getElem?_replicate_of_lt range]
    rw [List.getLastD_eq_getLast?,List.getLast?_eq_getElem?,hn,
      show xs = rows.map (List.map rankedProjection) from rfl,
      List.getElem?_map,List.getElem?_eq_getElem latest]
    simp only [Option.map_some,Option.getD_some,List.get_eq_getElem,row]

theorem paddedMembershipFlag_exact (s : SAT3) (h : 0 < (CNFTrace.normalized (CanonicalTrace.source s)).length)
    (j : Fin (2^CNFTrace.addressWidth (CanonicalTrace.source s)))
    (i : Fin (CanonicalTrace.source s).n) (sign : Bool) :
    ((paddedRankedSourceRows s).map (fun c => decide ((sign,i.val) ∈ c)))[j.val]? =
      some (decide ((i,sign) ∈ CNFTrace.rowClause (CanonicalTrace.source s) h j)) := by
  rw [List.getElem?_map,paddedRankedSourceRows_at s h j,Option.map_some]
  apply congrArg some
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq,CNFTrace.rowClause,List.mem_toFinset,List.mem_map]
  constructor
  · rintro ⟨l,m,eq⟩
    have parts := Prod.mk.inj eq
    have ind := Fin.ext parts.2
    exact ⟨l,m,Prod.ext ind parts.1⟩
  · rintro ⟨l,m,eq⟩
    have parts := Prod.mk.inj eq
    exact ⟨l,m,Prod.ext parts.2 (congrArg Fin.val parts.1)⟩

#print axioms paddedRankedSourceRows_length
#print axioms paddedMembershipFlag_exact

end WidthPaper.ReductionComplete.Normalize

