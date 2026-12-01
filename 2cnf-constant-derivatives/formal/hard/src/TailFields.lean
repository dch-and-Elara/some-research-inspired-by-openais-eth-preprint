import CrownLoops

namespace WidthPaper.FinalTail

open Emitter

def payloadSize (z : Bool) (k : Nat) : Nat := if z then 3*k+1 else 1
def padding (g : RawLayout) (inputs : Nat) : Nat :=
  let m := g.n-inputs
  if m%2 == 0 then 3 else if m == 1 then 2 else 0

theorem padding_eq (g : RawLayout) (inputs : Nat) :
    padding g inputs = CNFTrace.padCount (g.n-inputs) := by
  simp [padding,CNFTrace.padCount]
def publicIds (inputs : Nat) : List Nat := (List.range inputs).map (3*·)
def helperIds (padded inputs : Nat) : List Nat :=
  (List.range padded).filter (fun v => v ∉ publicIds inputs)

open private WidthPaper.Emitter.positiveOrder from FunctionalEmitter in
def orderedEdges (es : List RawEdge) : List RawEdge :=
  es.eraseDups.mergeSort WidthPaper.Emitter.positiveOrder

def broadcast (global : List Nat) (bags : List (List Nat)) : List (List Nat) :=
  bags.map fun b => (b++global).eraseDups.mergeSort (· ≤ ·)

/-- All offsets and lists for the two actual crowns. The graph and bags
share the same offsets, including the two independently placed payloads. -/
def tailFields (g : RawLayout) (inputs n : Nat) (z : Bool) : RawLayout :=
  let pad := padding g inputs
  let padded := g.n+pad
  let helpers := helperIds padded inputs
  let m := helpers.length
  let p := payloadSize z n
  let markers := ids (padded+p) m
  let start := padded+p+m
  let rects := (markers, publicIds inputs ++ ids padded p) ::
    bitRects markers helpers (List.range (Nat.clog 2 m))
  let r := 3*rects.length
  let second := start+r
  let k1 := 2*m+n
  let p' := payloadSize z k1
  let top := second+p'
  let es := g.edges.toList ++
    ((pathPairs g.n pad).map fun (u,v) => positiveEdge u v) ++
    ((pathPairs padded p).map fun (u,v) => positiveEdge u v) ++
    rectWrite start rects ++
    ((pathPairs second p').map fun (u,v) => positiveEdge u v) ++
    outerEdges start top r
  let bs := g.bags.toList ++ pathBags g.n pad ++ pathBags padded p ++
    markers.map (fun v => [v]) ++ pathBags second p'
  ⟨top+r,(orderedEdges es).toArray,(broadcast (ids start r ++ ids top r) bs).toArray,k1+2*r⟩

open private WidthPaper.Emitter.addPath WidthPaper.Emitter.addMarkerRow
  WidthPaper.Emitter.rectangle WidthPaper.Emitter.edge WidthPaper.Emitter.positiveOrder from FunctionalEmitter in
def emitTail (g : RawLayout) (inputs n : Nat) (z : Bool) : RawLayout :=
  let publics := publicIds inputs
  let (_,base) := WidthPaper.Emitter.addPath g (padding g inputs)
  let helpers := helperIds base.n inputs
  let m := helpers.length
  let (firstPayload,base) := WidthPaper.Emitter.addPath base (payloadSize z n)
  let (markers,first) := WidthPaper.Emitter.addMarkerRow base m
  let rstart := first.n
  let first := WidthPaper.Emitter.rectangle first markers (publics ++ firstPayload)
  let first := (List.range (Nat.clog 2 m)).foldl (fun g bit =>
    [false,true].foldl (fun h b =>
      let p := bitRect markers helpers bit b
      WidthPaper.Emitter.rectangle h p.1 p.2) g) first
  let r := first.n-rstart
  let k1 := 2*m+n
  let (_,second) := WidthPaper.Emitter.addPath first (payloadSize z k1)
  let outer := second.n
  let final := (List.range r).foldl (fun g i =>
    (List.range outer).foldl (fun h j => if j == rstart+i then h else
      WidthPaper.Emitter.edge h j (outer+i)) g) {second with n := outer+r}
  let global := ids rstart r ++ ids outer r
  {final with
    bags := final.bags.map (fun b => (b++global).eraseDups.mergeSort (· ≤ ·))
    edges := (final.edges.toList.eraseDups.mergeSort WidthPaper.Emitter.positiveOrder).toArray
    k := k1+2*r}

open private WidthPaper.Emitter.rectangle from FunctionalEmitter in
private theorem rect_with_first (g : RawLayout) (l r : List Nat) (ps : List (List Nat × List Nat)) :
    ps.foldl (fun h p => WidthPaper.Emitter.rectangle h p.1 p.2)
      (WidthPaper.Emitter.rectangle g l r) =
    appendFields g (3*((l,r)::ps).length) (rectWrite g.n ((l,r)::ps)) [] :=
  rect_fold_eq g ((l,r)::ps)

open private WidthPaper.Emitter.rectangle WidthPaper.Emitter.edge
  WidthPaper.Emitter.positiveOrder from FunctionalEmitter in
set_option pp.maxSteps 1300 in
theorem tail_exact (g : RawLayout) (inputs n : Nat) (z : Bool) :
    emitTail g inputs n z = tailFields g inputs n z := by
  unfold emitTail tailFields
  simp only [path_eq,marker_eq,appendFields]
  rw [bit_fold]
  rw [rect_with_first]
  simp [appendFields,List.append_assoc]
  generalize g.n + padding g inputs = padded
  generalize helperIds padded inputs = helpers
  generalize payloadSize z n = p
  generalize ids (padded+p) helpers.length = marks
  generalize (marks,publicIds inputs ++ ids padded p) ::
    bitRects marks helpers (List.range (Nat.clog 2 helpers.length)) = rects
  generalize payloadSize z (2*helpers.length+n) = p'
  have outer' (g : RawLayout) (a t r : Nat) :
      let x := (List.range r).foldl (fun g i => (List.range t).foldl
        (fun h j => if j = a+i then h else WidthPaper.Emitter.edge h j (t+i)) g) g
      x.n = g.n ∧ x.bags = g.bags ∧ x.edges.toList = g.edges.toList ++ outerEdges a t r := by
    have he := outer_fold g a t (List.range r)
    simp only [beq_iff_eq] at he
    exact ⟨he.1,he.2.2.1,he.2.2.2⟩
  refine ⟨(outer' _ _ _ _).1,?_,?_⟩
  · rw [(outer' _ _ _ _).2.2]
    simp [orderedEdges,List.append_assoc]
  · rw [(outer' _ _ _ _).2.1]
    simp [broadcast]

#print axioms tail_exact

end WidthPaper.FinalTail
