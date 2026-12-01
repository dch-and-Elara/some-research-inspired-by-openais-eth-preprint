import SchedulePositiveBags
import SchedulePositiveSorted
import ScheduleSharedInput

set_option autoImplicit false

namespace WidthPaper.ReductionComplete.Normalize

open FinalHard.Blocks StackWire ReadTwo CNFTrace CNFCompiler FinalTail Emitter

open private WidthPaper.Emitter.finiteGraph from FunctionalEmitter
open private WidthPaper.FinalEmitter.finite_graph_of_bounds from FiniteGateRows

abbrev positiveLiveEdgeWork (z : Bool) := positiveEdgeWork z+32
abbrev positiveLiveBagWork (z : Bool) := bagSectionsWork (positiveTriangleWork z)
abbrev positiveLiveDataWork (z : Bool) := positiveLiveEdgeWork z+positiveLiveBagWork z+2

abbrev positiveLiveEdgeBank (z : Bool) := firstBanks (positiveLiveEdgeWork z) (positiveLiveBagWork z)
abbrev positiveLiveBagBank (z : Bool) := nextBanks (positiveLiveEdgeWork z) (positiveLiveBagWork z)

def positiveLiveDim (z : Bool) (j : Bank 18) : Bank (positiveLiveDataWork z) :=
  positiveLiveBagBank z (positiveBagInput z (positiveTriangleDim z j))

def positiveLiveBagParts (z : Bool) : List (Bank (positiveLiveDataWork z)) :=
  [positiveLiveBagBank z (positiveBagInput z (positiveTriangleEvents z)),
   positiveLiveBagBank z (positiveBagInput z (positiveTrianglePad z)),
   positiveLiveDim z 4,positiveLiveDim z 1,positiveLiveDim z 9]

def positiveLiveEdges (z : Bool) : Bank (positiveLiveDataWork z) :=
  positiveLiveEdgeBank z (sortedNew (positiveEdgeWork z) (lexMain (lexControl 8)))

def positiveLiveEdgeCount (z : Bool) : Bank (positiveLiveDataWork z) :=
  positiveLiveEdgeBank z (sortedNew (positiveEdgeWork z) (lexMain (lexControl 5)))

def positiveLiveBags (z : Bool) : Bank (positiveLiveDataWork z) :=
  positiveLiveBagBank z (positiveBagsBank z)

def positiveLiveDataBlock (z : Bool) : Block (positiveLiveDataWork z) :=
  runBlocksOnInput (positiveSortedBlock z) (positiveBagsBlock z)

def positiveLiveDataBudget (L : Nat) (z : Bool) : Nat :=
  6*L+2+(positiveSortedBudget L z+positiveBagsBudget L z)

theorem positiveLiveDataBudget_poly (z : Bool) : StepPolynomial (fun L => positiveLiveDataBudget L z) :=
  (((StepPolynomial.constant 6).mul StepPolynomial.identity).add (StepPolynomial.constant 2)).add
    ((positiveSortedBudget_poly z).add (positiveBagsBudget_poly z))

private theorem sumLayoutCounts (g : RawLayout) (i n : Nat) (z : Bool) :
    (tailFields g i n z).bags.toList.length =
      g.bags.toList.length+padding g i+payloadSize z n+
        helperCount g i+payloadSize z (2*helperCount g i+n) := by
  simpa only [Array.length_toList] using tail_bag_count g i n z

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2500000 in
/-- Produce the two complete ordered tables and all header inputs in
one run on a live SAT word. The physical part counts add to the actual
overall bag count. -/
theorem positiveLiveDataBlock_runs (s : SAT3) (z : Bool) (live : CNFTrace.live (CanonicalTrace.source s)) :
    let p := CanonicalTrace.source s
    let net := Emitter.scheduledNet p z (Nat.zero_lt_of_lt live.2)
    let w := net.inputs+net.gates.size
    let F := FinalEmitter.scheduledRawRows net
    ∃ f : WireCNF w, WidthPaper.Emitter.finiteGraph w F = some f ∧
      ∃ t ≤ positiveLiveDataBudget s.word.length z, ∃ q : Store (positiveLiveDataWork z),
        let g := rawLayoutOf (triangleInstance f 0)
        let x := tailFields g net.inputs p.n z
        (positiveLiveDataBlock z).Run ((positiveLiveDataBlock z).machine.initial s.word).stack t q ∧
        q (positiveLiveEdges z) = (clauseFields x.edges.toList).reverse ∧
        q (positiveLiveEdgeCount z) = marks x.edges.toList.length ∧
        q (positiveLiveBags z) = (bagTable x.bags.toList).reverse ∧
        q (positiveLiveDim z 12) = marks x.n ∧ q (positiveLiveDim z 13) = marks x.k ∧
        (∀ j ∈ positiveLiveBagParts z, q j = marks (q j).length) ∧
        ((positiveLiveBagParts z).map fun j => (q j).length).sum = x.bags.toList.length := by
  dsimp only
  let p := CanonicalTrace.source s
  let net := Emitter.scheduledNet p z (Nat.zero_lt_of_lt live.2)
  let w := net.inputs+net.gates.size
  let F := FinalEmitter.scheduledRawRows net
  let i := net.inputs
  obtain ⟨f,hf,u,hu,qe,A,ct,edges⟩ := positiveSortedBlock_runs s z live
  obtain ⟨v,hv,qb,B,bags,dims,pad,events⟩ := positiveBagsBlock_runs s z live
  obtain ⟨f',hf',raw'⟩ := WidthPaper.FinalEmitter.finite_graph_of_bounds w F
    (triangleSourceBounds s z (Nat.zero_lt_of_lt live.2)).2.2
  have idf : f' = f := Option.some.inj (hf'.symm.trans hf)
  have raw := idf ▸ raw'
  let g := rawLayoutOf (triangleInstance f 0)
  let x := tailFields g i p.n z
  let base := 3*(w+F.length)
  let a := base+padCount (base-i)
  let m := a-i
  let q : Store (positiveLiveDataWork z) := twoStores qe qb
  have rows : g.bags.toList = numericTriangleBags w F := by
    rw [← raw,numericTriangleBags_exact]
    simp only [g,rawLayoutOf,List.toList_toArray]
  have ng : g.n = base := by
    have h : f.length = F.length := by simpa using congrArg List.length raw
    exact congrArg (fun n => 3*(w+n)) h
  have hi : i ≤ w := Nat.le_add_right _ _
  have tr : 3*i ≤ g.n := by rw [ng]; dsimp only [base]; omega
  have hpad : padding g i = padCount (base-i) := by rw [padding_eq,ng]
  have hm : helperCount g i = m := by unfold helperCount; rw [helperIds_length (tr.trans (Nat.le_add_right ..)),ng,hpad]
  have dx := crownOffsetDimensions_exact g i p.n z
  rw [hm,ng,hpad] at dx
  have lengthBags : g.bags.toList.length = F.length+w := by rw [rows]; simp [numericTriangleBags]
  have all := runBlocksOnInput_runs (positiveSortedBlock z) (positiveBagsBlock z) s.word qe qb u v A B
  have a12 : q (positiveLiveDim z 12) = marks x.n :=
    (twoStores_right ..).trans ((dims 12).trans dx.1)
  have a13 : q (positiveLiveDim z 13) = marks x.k :=
    (twoStores_right ..).trans ((dims 13).trans dx.2)
  have first : q (positiveLiveBagBank z (positiveBagInput z (positiveTriangleEvents z))) = marks (F.length+w) :=
    (twoStores_right ..).trans events
  have second : q (positiveLiveBagBank z (positiveBagInput z (positiveTrianglePad z))) = marks (padCount (base-i)) :=
    (twoStores_right ..).trans pad
  have third : q (positiveLiveDim z 4) = marks (payloadSize z p.n) :=
    (twoStores_right ..).trans ((dims 4).trans rfl)
  have fourth : q (positiveLiveDim z 1) = marks m := (twoStores_right ..).trans ((dims 1).trans rfl)
  have fifth : q (positiveLiveDim z 9) = marks (payloadSize z (2*m+p.n)) :=
    (twoStores_right ..).trans ((dims 9).trans rfl)
  have full := positiveNumericBags_eq F w i p.n z g ng hi rows
  have bagRead : q (positiveLiveBags z) = (bagTable x.bags.toList).reverse :=
    (twoStores_right ..).trans (by rw [bags,full])
  refine ⟨f,hf,_,Nat.add_le_add_left (Nat.add_le_add hu hv) _,q,all,
    (twoStores_left ..).trans edges,(twoStores_left ..).trans ct,bagRead,a12,a13,?_,?_⟩
  · intro j hj
    simp only [positiveLiveBagParts,List.mem_cons,List.not_mem_nil,or_false] at hj
    rcases hj with rfl|rfl|rfl|rfl|rfl <;> simp only [first,second,third,fourth,fifth,marks_len]
  · have h := sumLayoutCounts g i p.n z
    rw [lengthBags,hpad,hm] at h
    simp only [positiveLiveBagParts,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
      first,second,third,fourth,fifth,marks_len]
    change (F.length+w)+(padCount (base-i)+(payloadSize z p.n+(m+(payloadSize z (2*m+p.n)+0)))) = x.bags.toList.length
    simpa only [Nat.add_assoc,Nat.add_zero] using h.symm

#print axioms positiveLiveDataBudget_poly
#print axioms positiveLiveDataBlock_runs

end WidthPaper.ReductionComplete.Normalize

