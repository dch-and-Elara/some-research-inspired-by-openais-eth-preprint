import PrefixDimensions
import ActualTriangle

namespace WidthPaper.FinalTail

open Emitter

abbrev RawEdge := RawLiteral × RawLiteral

def positiveEdge (u v : Nat) : RawEdge := ((min u v,true),(max u v,true))

def ids (start count : Nat) : List Nat := (List.range count).map (start+·)

def pathPairs (start count : Nat) : List (Nat × Nat) :=
  let a := ids start count
  a.zip a.tail

def pathBags (start count : Nat) : List (List Nat) :=
  let a := ids start count
  (a.head?.toList.map fun x => [x]) ++ (pathPairs start count).map fun (x,y) => [x,y]

def rectEdges (start : Nat) (left right : List Nat) : List RawEdge :=
  [positiveEdge start (start+1),positiveEdge (start+1) (start+2)] ++
    left.map (positiveEdge · start) ++ right.map (positiveEdge (start+2))

open private WidthPaper.Emitter.edge from FunctionalEmitter in
theorem pathFold (pairs : List (Nat × Nat)) (g : RawLayout) :
    let x := pairs.foldl (fun h (u,v) =>
      { WidthPaper.Emitter.edge h u v with bags := h.bags.push [u,v] }) g
    x.n = g.n ∧ x.k = g.k ∧
      x.edges.toList = g.edges.toList ++ pairs.map (fun (u,v) => positiveEdge u v) ∧
      x.bags.toList = g.bags.toList ++ pairs.map (fun (u,v) => [u,v]) := by
  induction pairs generalizing g with
  | nil => simp
  | cons p ps ih =>
    obtain ⟨u,v⟩ := p
    simpa [List.append_assoc,WidthPaper.Emitter.edge,positiveEdge] using
      ih { WidthPaper.Emitter.edge g u v with bags := g.bags.push [u,v] }

open private WidthPaper.Emitter.addPath WidthPaper.Emitter.edge from FunctionalEmitter in
theorem addPath_fields (g : RawLayout) (d : Nat) :
    let x := WidthPaper.Emitter.addPath g d
    x.1 = ids g.n d ∧ x.2.n = g.n+d ∧ x.2.k = g.k ∧
      x.2.edges.toList = g.edges.toList ++ (pathPairs g.n d).map (fun (u,v) => positiveEdge u v) ∧
      x.2.bags.toList = g.bags.toList ++ pathBags g.n d := by
  unfold WidthPaper.Emitter.addPath
  simp only [Id.run,Bind.bind,Pure.pure]
  generalize h : ids g.n d = a
  have hx : (List.range d).map (g.n+·) = a := h
  rw [hx]
  cases a with
  | nil => simp [pathPairs,pathBags,h]
  | cons v vs =>
    have hh := pathFold ((v::vs).zip vs)
      { g with n := g.n+d, bags := g.bags.push [v] }
    let z : RawLayout := { g with n := g.n+d, bags := g.bags.push [v] }
    let f (a : Nat × Nat) (r : RawLayout) : Id RawLayout :=
      let r' := WidthPaper.Emitter.edge r a.1 a.2
      {r' with bags := r'.bags.push [a.1,a.2]}
    have hf := List.idRun_forIn_yield_eq_foldl ((v::vs).zip vs) f z
    change (forIn (m := Id) ((v::vs).zip vs) z (fun a r => .yield (f a r)) : RawLayout) =
      ((v::vs).zip vs).foldl (fun r a => f a r) z at hf
    change (v::vs) = (v::vs) ∧
      (let x := (forIn (m := Id) ((v::vs).zip vs) z (fun a r => .yield (f a r)) : RawLayout)
       x.n = g.n+d ∧ x.k = g.k ∧
       x.edges.toList = g.edges.toList ++ (pathPairs g.n d).map (fun (u,v) => positiveEdge u v) ∧
       x.bags.toList = g.bags.toList ++ pathBags g.n d)
    rw [hf]
    refine ⟨rfl,?_⟩
    simpa [f,z,WidthPaper.Emitter.edge,pathPairs,pathBags,h,List.append_assoc] using hh

open private WidthPaper.Emitter.addMarkerRow from FunctionalEmitter in
theorem addMarker_fields (g : RawLayout) (m : Nat) :
    let x := WidthPaper.Emitter.addMarkerRow g m
    x.1 = ids g.n m ∧ x.2.n = g.n+m ∧ x.2.k = g.k ∧ x.2.edges = g.edges ∧
      x.2.bags.toList = g.bags.toList ++ (ids g.n m).map (fun v => [v]) := by
  simp [WidthPaper.Emitter.addMarkerRow,ids]

open private WidthPaper.Emitter.edge from FunctionalEmitter in
theorem edgeFold (vs : List Nat) (g : RawLayout) (f : Nat → Nat × Nat) :
    let x := vs.foldl (fun h v => WidthPaper.Emitter.edge h (f v).1 (f v).2) g
    x.n = g.n ∧ x.k = g.k ∧ x.bags = g.bags ∧
      x.edges.toList = g.edges.toList ++ vs.map (fun v => positiveEdge (f v).1 (f v).2) := by
  induction vs generalizing g with
  | nil => simp
  | cons v vs ih =>
    simpa [WidthPaper.Emitter.edge,positiveEdge,List.append_assoc] using
      ih (WidthPaper.Emitter.edge g (f v).1 (f v).2)

open private WidthPaper.Emitter.rectangle WidthPaper.Emitter.edge from FunctionalEmitter in
theorem rectangle_fields (g : RawLayout) (left right : List Nat) :
    let x := WidthPaper.Emitter.rectangle g left right
    x.n = g.n+3 ∧ x.k = g.k ∧ x.bags = g.bags ∧
      x.edges.toList = g.edges.toList ++ rectEdges g.n left right := by
  unfold WidthPaper.Emitter.rectangle
  dsimp only
  let a := g.n
  let start := WidthPaper.Emitter.edge (WidthPaper.Emitter.edge {g with n := a+3} a (a+1))
    (a+1) (a+2)
  let mid := left.foldl (fun h v => WidthPaper.Emitter.edge h v a) start
  have h₁ := edgeFold left start (fun v => (v,a))
  have h₂ := edgeFold right mid (fun v => (a+2,v))
  change mid.n = start.n ∧ mid.k = start.k ∧ mid.bags = start.bags ∧ _ at h₁
  rcases h₁ with ⟨h₁n,h₁k,h₁b,h₁e⟩
  rcases h₂ with ⟨h₂n,h₂k,h₂b,h₂e⟩
  refine ⟨h₂n.trans h₁n,h₂k.trans h₁k,h₂b.trans h₁b,?_⟩
  rw [h₂e,h₁e]
  simp [start,a,WidthPaper.Emitter.edge,rectEdges,positiveEdge,List.append_assoc]

#print axioms addPath_fields
#print axioms addMarker_fields
#print axioms rectangle_fields

end WidthPaper.FinalTail
