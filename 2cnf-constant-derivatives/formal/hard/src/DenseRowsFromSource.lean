import DenseDictionary
import DenseFuse
import DenseRankPipeline
import DenseTableWord

set_option autoImplicit false

namespace WidthPaper.ReductionComplete.Normalize

open ReadTwo

/-- From a raw word of a legal SAT3 instance to the exact serialized
key/rank rows used by the physical lookup routine. -/
def rowsFromSource : Program := dictionaryProgram.then DenseTable.program

def rowsMachine : Machine := StackWire.flatten rowsFromSource

theorem rowsFromSource_runs (s : SAT3) :
    let L := s.word.length
    ∃ t ≤ 4033*L+52+(sortStepCost L L+1)*L+18*(L*(2*L+1))+(27*L+7)*(3*L),
      rowsFromSource.Runs s.word t (DenseTable.rowWire (DenseRank.sparseKeys s) 0) := by
  dsimp only
  obtain ⟨a,ha,ar⟩ := canonical_dictionary_runs s
  obtain ⟨b,hb,br⟩ := DenseTable.program_runs (DenseRank.sparseKeys s)
  obtain ⟨cnt,cap⟩ := DenseRank.sparseKeys_fit s
  let L := s.word.length
  let K := DenseRank.sparseKeys s
  have hkey (ks : List Word) (bound : ∀ k ∈ ks, k.length ≤ L) :
      (DenseTable.keyWire ks).length ≤ ks.length*(2*L+1) := by
    induction ks with
    | nil => simp [DenseTable.keyWire]
    | cons k ks ih =>
      have e := bound k (by simp)
      have f := ih (fun x hx => bound x (by simp [hx]))
      change (ks.flatMap StackLookup.field).length ≤ ks.length*(2*L+1) at f
      simp only [DenseTable.keyWire,List.flatMap_cons,List.length_append,field_length,
        List.length_cons,Nat.add_mul,Nat.one_mul]
      omega
  have keyBound := (hkey K cap).trans (Nat.mul_le_mul_right (2*L+1) cnt)
  have costBound : (9*K.length+7)*K.length ≤ (27*L+7)*(3*L) :=
    Nat.mul_le_mul (by change K.length ≤ 3*L at cnt; omega) cnt
  have expand : 4*(3*L*(2*L+1)) = 12*(L*(2*L+1)) := by ring
  have grow := Nat.mul_le_mul_left 4 keyBound
  rw [expand] at grow
  change b ≤ 4*(DenseTable.keyWire K).length+(9*K.length+7)*K.length+2 at hb
  refine ⟨a+1+b,?_,.then ar br⟩
  change a ≤ 4033*L+49+(sortStepCost L L+1)*L+6*(L*(2*L+1)) at ha
  change _ ≤ 4033*L+52+(sortStepCost L L+1)*L+18*(L*(2*L+1))+(27*L+7)*(3*L)
  omega

/-- One primitive transition table, with no caller supplying keys or
an intermediate rank table. -/
theorem rowsMachine_runs (s : SAT3) :
    let L := s.word.length
    ∃ t ≤ 4033*L+52+(sortStepCost L L+1)*L+18*(L*(2*L+1))+(27*L+7)*(3*L),
      rowsMachine.Runs (rowsMachine.initial s.word) t
        (DenseTable.rowWire (DenseRank.sparseKeys s) 0) := by
  dsimp only
  obtain ⟨t,ht,run⟩ := rowsFromSource_runs s
  obtain ⟨u,hu,done⟩ := StackWire.flatten_runs run
  exact ⟨u,hu.trans ht,done⟩

#print axioms rowsFromSource_runs
#print axioms rowsMachine_runs

end WidthPaper.ReductionComplete.Normalize

