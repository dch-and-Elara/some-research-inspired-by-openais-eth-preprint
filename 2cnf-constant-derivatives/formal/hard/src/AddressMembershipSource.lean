import AddressCompleteFromSource
import AddressRowHitStream

set_option autoImplicit false

namespace WidthPaper.ReductionComplete.Normalize

open ReadTwo FinalHard.Blocks StackWire

def paddedRankedSourceRows (s : SAT3) : List (List RankedLiteral) :=
  let rows := emitterRows s
  rows ++ List.replicate (2^Nat.clog 2 rows.length-rows.length) (rows.getLastD [])

theorem paddedKeys_encoding (s : SAT3) (positive : 0 < (emitterRows s).length) :
    paddedAddressWord s = codedRowsWord (sourceAddressWidth s) (paddedRankedSourceRows s) := by
  let xs := emitterRows s
  let f := paddedRowKey (sourceAddressWidth s)
  have atLast : xs.length-1 < xs.length := by change 0 < xs.length at positive; omega
  have last : (xs.map f).getLastD [] = f (xs.getLastD []) := by
    simp only [List.getLastD_eq_getLast?,List.getLast?_eq_getElem?,List.length_map,List.getElem?_map,
      List.getElem?_eq_getElem atLast,Option.map_some,Option.getD_some]
  have eq : extendAddressRows (xs.map f) = (paddedRankedSourceRows s).map f := by
    change xs.map f++List.replicate (2^Nat.clog 2 (xs.map f).length-(xs.map f).length)
      ((xs.map f).getLastD []) = (xs++List.replicate (2^Nat.clog 2 xs.length-xs.length) (xs.getLastD [])).map f
    rw [last,List.length_map,List.map_append,List.map_replicate]
  change taggedRows (extendAddressRows (xs.map f)) = _
  rw [eq]
  simp only [taggedRows,codedRowsWord,f,List.flatMap_map]

theorem paddedMembershipScan_runs (s : SAT3) (nonempty : 0 < (emitterRows s).length)
    (out : Word) (target : RankedLiteral) :
    let C := paddedAddressCost s.word.length
    ∃ t ≤ (74*C+16)*C+1,
      addressMembershipScan.Run (hitStreamState (paddedAddressWord s) out target) t
        (hitStreamState [] (((paddedRankedSourceRows s).map (fun c => decide (target ∈ c))).reverse++out) target) := by
  dsimp only
  let C := paddedAddressCost s.word.length
  let R := paddedRankedSourceRows s
  let W := sourceAddressWidth s
  obtain ⟨a,ha,gen⟩ := paddedAddressMachine_runs s
  obtain ⟨st,run,word⟩ := primitive_frame gen
  have grown := grow_on_bank run 1
  change (st 1).length ≤ ((paddedAddressMachine.initial s.word).stack 1).length+a at grown
  rw [word,show (paddedAddressMachine.initial s.word).stack 1 = [] from rfl,List.length_nil,Nat.zero_add] at grown
  have small : (paddedAddressWord s).length ≤ C := grown.trans ha
  have enc := paddedKeys_encoding s nonempty
  rw [enc] at small
  have count (cs : List (List RankedLiteral)) : cs.length ≤ (codedRowsWord W cs).length := by
    induction cs with
    | nil => exact le_rfl
    | cons c cs ih =>
      rw [show codedRowsWord W (c::cs) =
        StackLookup.field (paddedRowKey W c)++codedRowsWord W cs from rfl,List.length_append,field_length]
      simp only [List.length_cons]
      omega
  obtain ⟨t,ht,scan⟩ := addressMembershipScan_runs R W C out target small
  change addressMembershipScan.Run (hitStreamState (codedRowsWord (sourceAddressWidth s) (paddedRankedSourceRows s)) out target)
    t _ at scan
  rw [← enc] at scan
  have cc : R.length ≤ C := (count R).trans small
  have mul := Nat.mul_le_mul_left (74*C+16) cc
  exact ⟨t,by change t ≤ (74*C+16)*C+1; omega,scan⟩

#print axioms paddedKeys_encoding
#print axioms paddedMembershipScan_runs

end WidthPaper.ReductionComplete.Normalize

