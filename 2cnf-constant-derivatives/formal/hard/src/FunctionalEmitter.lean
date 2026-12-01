import TriangleLayout
import EasyEmitter
import CanonicalSchedule

namespace WidthPaper.Emitter

open CNFCompiler

private def gatePins : Gate Nat → List Nat
  | .const _ => []
  | .not x => [x]
  | .and x y | .xor x y => [x,y]

private def rows : List Nat → List (List RawLiteral)
  | [] => [[]]
  | i :: is => [false,true].flatMap (fun b => (rows is).map (fun row => (i,b) :: row))

private def rowClauses (op : Gate Nat) (out : Nat) : RawCNF :=
  (rows (gatePins op).eraseDups).map fun row =>
    let found := fun i => ((row.find? fun l => l.1 == i).map Prod.snd).getD false
    row.map (fun (i,b) => (i,!b)) ++ [(out,op.eval found)]

private def finiteLiteral (n : Nat) (l : RawLiteral) : Option (Literal n) :=
  if h : l.1 < n then some ⟨⟨l.1,h⟩,l.2⟩ else none

private def finiteGraph (w : Nat) (f : RawCNF) : Option (WireCNF w) :=
  f.mapM (List.mapM (finiteLiteral w))

structure RawLayout where
  n : Nat
  edges : Array (RawLiteral × RawLiteral)
  bags : Array (List Nat)
  k : Nat
  deriving Inhabited

private def RawLayout.ofInstance (x : PathInstance) : RawLayout :=
  ⟨x.n, (x.clauses.map fun (a,b) => ((a.index.val,a.sign),(b.index.val,b.sign))).toArray,
    (x.bags.map (List.map Fin.val)).toArray, x.budget⟩

def RawLayout.toInstance (g : RawLayout) : Option PathInstance := do
  let clauses ← g.edges.toList.mapM fun (a,b) => do
    return (← finiteLiteral g.n a, ← finiteLiteral g.n b)
  let bags ← g.bags.toList.mapM (List.mapM fun i =>
    if h : i < g.n then some (⟨i,h⟩ : Fin g.n) else none)
  return ⟨g.n,clauses,g.k,bags⟩

private def edge (g : RawLayout) (u v : Nat) : RawLayout :=
  {g with edges := g.edges.push ((min u v,true),(max u v,true))}

private def addPath (g : RawLayout) (len : Nat) : List Nat × RawLayout := Id.run do
  let ids := (List.range len).map (g.n+·)
  let mut out := {g with n := g.n+len}
  if let p :: _ := ids then
    out := {out with bags := out.bags.push [p]}
    for (u,v) in ids.zip ids.tail do
      out := edge out u v
      out := {out with bags := out.bags.push [u,v]}
  return (ids,out)

private def addMarkerRow (g : RawLayout) (count : Nat) : List Nat × RawLayout :=
  let ids := (List.range count).map (g.n+·)
  (ids,{g with n := g.n+count, bags := g.bags ++ (ids.map (fun v => [v])).toArray})

private def rectangle (g : RawLayout) (left right : List Nat) : RawLayout :=
  let a := g.n
  let c := a+1
  let b := a+2
  let start := edge (edge {g with n := a+3} a c) c b
  let mid := left.foldl (fun h v => edge h v a) start
  right.foldl (fun h v => edge h b v) mid

private def positiveOrder (a b : RawLiteral × RawLiteral) : Bool :=
  a.1.1 < b.1.1 || (a.1.1 == b.1.1 && a.2.1 ≤ b.2.1)

inductive PositiveInput where
  | fixed (accept : Bool)
  | nontrivial (denseCount : Nat) (net : ScheduledNet)

/-- Shared entry for both targets and both output families. -/
def positiveInput (s : SAT3) (zero : Bool) : PositiveInput :=
  let p := canonicalDense s
  let clauses := CNFTrace.normalized p
  if [] ∈ clauses then .fixed false
  else if h : 1 < clauses.length then
    .nontrivial p.n (scheduledNet p zero (Nat.zero_lt_of_lt h))
  else .fixed true

theorem positiveInput_nontrivial (s : SAT3) (zero : Bool)
    (he : [] ∉ CNFTrace.normalized (canonicalDense s))
    (h : 1 < (CNFTrace.normalized (canonicalDense s)).length) :
    positiveInput s zero =
      .nontrivial (canonicalDense s).n
        (scheduledNet (canonicalDense s) zero (Nat.zero_lt_of_lt h)) := by
  simp [positiveInput,he,h]

/-- Executable positive compiler, including both payload branches, the
logarithmic rectangle replacement, and the literal outer crown. -/
def emitPositive (s : SAT3) (zero : Bool) : Option RawLayout := do
  match positiveInput s zero with
  | .fixed accept => return .ofInstance (fixedInstance zero accept)
  | .nontrivial n net =>
    let wires := net.inputs + net.gates.size
    let gateCNF := (List.finRange net.gates.size).flatMap (fun i =>
      rowClauses net.gates[i.val] (net.inputs+i.val)) ++ [[(net.output,true)]]
    let gateCNF ← finiteGraph wires gateCNF
    let base := RawLayout.ofInstance (triangleInstance gateCNF 0)
    let publics := (List.range net.inputs).map (3*·)
    let numHelpers := base.n-net.inputs
    let pad := if numHelpers%2 == 0 then 3 else if numHelpers == 1 then 2 else 0
    let (_,base) := addPath base pad
    let helpers := (List.range base.n).filter (fun v => v ∉ publics)
    let m := helpers.length
    let (firstPayload,base) := addPath base (if zero then 3*n+1 else 1)
    let (markers,first) := addMarkerRow base m
    let rstart := first.n
    let first := rectangle first markers (publics ++ firstPayload)
    let first := (List.range (Nat.clog 2 m)).foldl (fun g bit =>
      [false,true].foldl (fun h b =>
        let l := (markers.zipIdx.filter (fun (_,i) => i.testBit bit == b)).map Prod.fst
        let r := (helpers.zipIdx.filter (fun (_,i) => i.testBit bit != b)).map Prod.fst
        rectangle h l r) g) first
    let r := first.n-rstart
    let k1 := 2*m+n
    let (_,second) := addPath first (if zero then 3*k1+1 else 1)
    let outer := second.n
    let final := (List.range r).foldl (fun g i =>
      (List.range outer).foldl (fun h j => if j == rstart+i then h else edge h j (outer+i)) g)
      {second with n := outer+r}
    let global := (List.range r).map (rstart+·) ++ (List.range r).map (outer+·)
    return {final with
      bags := final.bags.map (fun b => (b++global).eraseDups.mergeSort (· ≤ ·))
      edges := (final.edges.toList.eraseDups.mergeSort positiveOrder).toArray
      k := k1+2*r}

private structure Lift where
  graph : RawLayout
  block : Nat
  active : List Nat
  cursor : Array Nat
  ranks : Array Nat

private def Lift.position (l : Lift) (v j : Nat) : Nat := v*l.block+j

private def Lift.add (l : Lift) (v : Nat) : Lift :=
  let active := v :: l.active
  {l with active, graph := {l.graph with bags := l.graph.bags.push (active.mergeSort (· ≤ ·))}}

private def Lift.drop (l : Lift) (v : Nat) : Lift :=
  let active := l.active.erase v
  {l with active, graph := {l.graph with bags := l.graph.bags.push (active.mergeSort (· ≤ ·))}}

private def Lift.clause (l : Lift) (u : RawLiteral) (v : Nat) : Lift :=
  {l with graph := {l.graph with edges := l.graph.edges.push (u,(v,true))}}

private def Lift.advance (l : Lift) (v target : Nat) : Lift := Id.run do
  let start := l.cursor[v]!
  let mut out := l
  for delta in List.range (target-start) do
    let old := start+delta
    let u := out.position v old
    let w := out.position v (old+1)
    out := (out.add w).clause (u,false) w
    if old ≠ 0 then out := out.drop u
  return {out with cursor := out.cursor.set! v target}

private def degree (g : RawLayout) (v : Nat) : Nat :=
  (g.edges.toList.filter (fun e => e.1.1 == v || e.2.1 == v)).length

/-- The same earliest-common-bag port schedule as the signed emitter,
using stride four and physically emitting every add/drop snapshot. -/
def emitSigned (g : RawLayout) (zero : Bool) : Option RawLayout := do
  let first ← (List.range g.n).mapM (fun v => g.bags.toList.findIdx? (fun b => v ∈ b))
  let last ← (List.range g.n).mapM (fun v => do
    let back ← g.bags.toList.reverse.findIdx? (fun b => v ∈ b)
    return g.bags.size-1-back)
  let first := first.toArray
  let last := last.toArray
  let block := 4*((List.range g.n).map (degree g)).foldl max 0
  if block == 0 then none else
    let n := g.n * block
    let k := if zero then block*g.k else n - g.n + g.k
    let mut l : Lift := ⟨⟨n,#[],#[],k⟩,block,[],Array.replicate g.n 0,Array.replicate g.n 0⟩
    for t in List.range g.bags.size do
      for v in List.range g.n do
        if first[v]! == t then
          l := l.add (l.position v 0)
      for ((u,_),(v,_)) in g.edges do
        if max first[u]! first[v]! == t then
          let j := l.ranks[u]!
          let h := l.ranks[v]!
          l := (l.advance u (4*j)).advance v (4*h+1)
          l := l.clause (l.position u (4*j),true) (l.position v (4*h+1))
          l := {l with ranks := (l.ranks.set! u (j+1)).set! v (h+1)}
      for v in List.range g.n do
        if last[v]! == t then
          l := l.advance v (block-1)
          let u := l.position v (block-1)
          let w := l.position v 0
          l := ((l.clause (u,false) w).drop u).drop w
    return l.graph

def emitFunctional (s : SAT3) (zero signed : Bool) : Option PathInstance := do
  let g ← emitPositive s zero
  let g ← if signed then emitSigned g zero else some g
  g.toInstance

end WidthPaper.Emitter
