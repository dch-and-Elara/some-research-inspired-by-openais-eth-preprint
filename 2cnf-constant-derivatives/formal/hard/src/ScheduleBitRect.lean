import ScheduleEndpointFilter
import TailFields

set_option autoImplicit false

namespace WidthPaper.ReductionComplete.Normalize

open FinalHard.Blocks StackWire FinalTail

open private WidthPaper.ReductionComplete.Normalize.endpointWire from ScheduleRectangleEdges

private abbrev endpointBits := WidthPaper.ReductionComplete.Normalize.endpointWire
private def filterStore (tape : Word) (r j : Nat) (out : Word) : Store 28 :=
  twoStores (endpointFilterStore tape r j out) (fun _ : Bank 14 => [])

def bitRectEndpointBlock (polarity : Bool) : Block 58 :=
  (liftBlock (firstBanks 28 28) (endpointFilter polarity)).seq
    (liftBlock (nextBanks 28 28) (endpointFilter (!polarity)))

def bitRectEndpointInput (markers helpers : List Nat) (j : Nat) : Store 58 :=
  twoStores (filterStore (endpointBits markers) 0 j []) (filterStore (endpointBits helpers) 0 j [])

def bitRectEndpointOutput (markers helpers : List Nat) (j : Nat) (polarity : Bool) : Store 58 :=
  let p := bitRect markers helpers j polarity
  twoStores (filterStore [] markers.length j (endpointBits p.1).reverse)
    (filterStore [] helpers.length j (endpointBits p.2).reverse)

private theorem selectByBit (ls : List (Nat × Nat)) (j : Nat) (b : Bool) :
    (ls.filterMap fun (v,i) => if i.testBit j == b then some v else none) =
      (ls.filter (fun x => x.2.testBit j == b)).map Prod.fst := by
  rw [← List.filterMap_eq_map',List.filterMap_filter]

/-- Consume both physical candidate lists and split them by opposite
rank-bit values, exactly as required for this inner-crown rectangle. -/
theorem bitRectEndpointBlock_runs (markers helpers : List Nat) (j M : Nat) (b : Bool)
    (ml : markers.length ≤ M) (hl : helpers.length ≤ M)
    (mv : ∀ v ∈ markers, v ≤ M) (hv : ∀ v ∈ helpers, v ≤ M) (jb : j ≤ M) :
    ∃ t ≤ ((11*M+11)*M+32*M+23)*(markers.length+helpers.length)+2,
      (bitRectEndpointBlock b).Run (bitRectEndpointInput markers helpers j) t
        (bitRectEndpointOutput markers helpers j b) := by
  obtain ⟨u,hu,A⟩ := endpointFilter_runs markers 0 j M [] b mv (by simpa using ml) jb
  obtain ⟨v,hv',B⟩ := endpointFilter_runs helpers 0 j M [] (!b) hv (by simpa using hl) jb
  simp only [Nat.zero_add,List.append_nil] at A B
  rw [selectByBit] at A B
  have flips (x : Nat × Nat) : (x.2.testBit j == !b) = (x.2.testBit j != b) := by
    cases b <;> cases x.2.testBit j <;> rfl
  have same : (helpers.zipIdx.filter fun x => x.2.testBit j == !b) =
      helpers.zipIdx.filter (fun x => x.2.testBit j != b) :=
    List.filter_congr (fun x _ => flips x)
  rw [same] at B
  have all := Block.seq_run (lift_first_run (filterStore (endpointBits helpers) 0 j []) A)
    (lift_next_run (filterStore [] markers.length j (endpointBits (bitRect markers helpers j b).1).reverse) B)
  exact ⟨u+v,by rw [Nat.mul_add]; omega,all⟩

#print axioms bitRectEndpointBlock_runs

end WidthPaper.ReductionComplete.Normalize
