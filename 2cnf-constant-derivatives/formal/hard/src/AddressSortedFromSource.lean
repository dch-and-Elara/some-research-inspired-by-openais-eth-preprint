import AddressKeyStream
import AddressTableSpec

set_option autoImplicit false

namespace WidthPaper.ReductionComplete.Normalize

open ReadTwo FinalHard.Blocks StackWire

def sourceAddressWidth (s : SAT3) : Nat :=
  rankWireWidth ((sourceRankRows s).map canonicalLits)

/-- Actual ordered, duplicate-free address rows in the fixed-width key
encoding. The row code end marker is followed by zero padding. -/
def canonicalAddressWord (s : SAT3) : Word :=
  codedRowsWord (sourceAddressWidth s) (emitterRows s)

def addressRowsMachine : Machine :=
  flatten ((Program.primitive localNormalizeSource).then (rowKeyProgram.then sortKeysProgram))

def addressSortCost (L : Nat) : Nat :=
  (sortStepCost L L+1)*L+6*L+6*(L*(2*L+1))+5

def addressRowsCost (L : Nat) : Nat :=
  let C := localNormalizeCost L
  let K := physicalKeyCost C
  C+2+K+addressSortCost K

private theorem physSize {m : Machine} {w out : Word} {t : Nat}
    (r : m.Runs (m.initial w) t out) : out.length ≤ t := by
  obtain ⟨z,exec,eq⟩ := primitive_frame r
  have h := grow_on_bank exec 1
  change (z 1).length ≤ ((m.initial w).stack 1).length+t at h
  rw [eq,show (m.initial w).stack 1 = [] from rfl,List.length_nil,Nat.zero_add] at h
  exact h

private theorem key_cost_mono {a b : Nat} (h : a ≤ b) :
    physicalKeyCost a ≤ physicalKeyCost b := by
  unfold physicalKeyCost
  gcongr

private theorem sort_cost_mono {a b : Nat} (h : a ≤ b) :
    addressSortCost a ≤ addressSortCost b := by
  unfold addressSortCost sortStepCost
  gcongr

theorem addressRowsMachine_runs (s : SAT3) :
    ∃ t ≤ addressRowsCost s.word.length,
      addressRowsMachine.Runs (addressRowsMachine.initial s.word) t (canonicalAddressWord s) := by
  let rows := (sourceRankRows s).map canonicalLits
  let width := sourceAddressWidth s
  let nums := rows.map (rowKeyNumber width)
  have small (row : List RankedLiteral) (h : row ∈ rows) : row.length ≤ 3 := by
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp h
    exact (strictSort_length _ _).trans (sourceRankRows_small s c hc)
  have fit (row : List RankedLiteral) (h : row ∈ rows) : (rowKeyBits row).length ≤ width :=
    (rowKey_length_le row (small row h)).trans (Nat.add_le_add_right (rankedClause_len_le rows row h) 2)
  obtain ⟨a,ha,localRun⟩ := localNormalizeSource_runs s
  obtain ⟨b,hb,keyRun⟩ := rowKeyProgram_runs rows small
  obtain ⟨d,hd,sorting⟩ := sortKeysProgram_runs nums
  change rowKeyProgram.Runs (rankRowsWord rows) b (numericKeys nums) at keyRun
  have spec : numericKeys (sortedIDs nums) = canonicalAddressWord s := by
    unfold nums
    rw [sortedEmitterKeys s width fit]
    simp only [numericKeys,List.flatMap_map,Function.comp_def,rowKeyNumber_payload,
      canonicalAddressWord,codedRowsWord,width]
  rw [spec] at sorting
  have body : ((Program.primitive localNormalizeSource).then (rowKeyProgram.then sortKeysProgram)).Runs
      s.word (a+1+(b+1+d)) (canonicalAddressWord s) :=
    .then (.primitive localRun) (.then keyRun sorting)
  obtain ⟨t,ht,flat⟩ := flatten_runs body
  have rlen : (rankRowsWord rows).length ≤ localNormalizeCost s.word.length := (physSize localRun).trans ha
  have da : physicalKeyCost (rankRowsWord rows).length ≤ physicalKeyCost (localNormalizeCost s.word.length) :=
    key_cost_mono rlen
  have b' := hb.trans da
  obtain ⟨v,hv,keyFlat⟩ := flatten_runs keyRun
  have klen : (numericKeys nums).length ≤ physicalKeyCost (localNormalizeCost s.word.length) :=
    ((physSize keyFlat).trans hv).trans b'
  have d' : d ≤ addressSortCost (physicalKeyCost (localNormalizeCost s.word.length)) :=
    (show d ≤ addressSortCost (numericKeys nums).length from hd).trans (sort_cost_mono klen)
  exact ⟨t,by dsimp only [addressRowsCost]; omega,flat⟩

#print axioms addressRowsMachine_runs

end WidthPaper.ReductionComplete.Normalize

