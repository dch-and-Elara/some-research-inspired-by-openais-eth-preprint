import TailPrimitives

namespace WidthPaper.FinalTail

open Emitter

theorem raw_ext {g h : RawLayout} (hn : g.n = h.n) (he : g.edges.toList = h.edges.toList)
    (hb : g.bags.toList = h.bags.toList) (hk : g.k = h.k) : g = h := by
  cases g
  cases h
  simp_all

def appendFields (g : RawLayout) (extra : Nat) (es : List RawEdge)
    (bs : List (List Nat)) : RawLayout :=
  ⟨g.n+extra,(g.edges.toList++es).toArray,(g.bags.toList++bs).toArray,g.k⟩

open private WidthPaper.Emitter.addPath WidthPaper.Emitter.addMarkerRow
  WidthPaper.Emitter.rectangle from FunctionalEmitter in
theorem path_eq (g : RawLayout) (p : Nat) :
    WidthPaper.Emitter.addPath g p =
      (ids g.n p,appendFields g p ((pathPairs g.n p).map fun (a,b) => positiveEdge a b)
        (pathBags g.n p)) := by
  obtain ⟨hids,hn,hk,he,hb⟩ := addPath_fields g p
  exact Prod.ext hids (raw_ext hn (by simpa [appendFields] using he)
    (by simpa [appendFields] using hb) hk)

open private WidthPaper.Emitter.addMarkerRow from FunctionalEmitter in
theorem marker_eq (g : RawLayout) (m : Nat) :
    WidthPaper.Emitter.addMarkerRow g m =
      (ids g.n m,appendFields g m [] ((ids g.n m).map fun v => [v])) := by
  obtain ⟨hids,hn,hk,he,hb⟩ := addMarker_fields g m
  exact Prod.ext hids (raw_ext hn (by simp [appendFields,he])
    (by simpa [appendFields] using hb) hk)

open private WidthPaper.Emitter.rectangle from FunctionalEmitter in
theorem rect_eq (g : RawLayout) (l r : List Nat) :
    WidthPaper.Emitter.rectangle g l r = appendFields g 3 (rectEdges g.n l r) [] := by
  obtain ⟨hn,hk,hb,he⟩ := rectangle_fields g l r
  exact raw_ext hn (by simpa [appendFields] using he) (by simp [appendFields,hb]) hk

def rectWrite (start : Nat) : List (List Nat × List Nat) → List RawEdge
  | [] => []
  | (l,r)::ps => rectEdges start l r ++ rectWrite (start+3) ps

open private WidthPaper.Emitter.rectangle from FunctionalEmitter in
theorem rect_fold_eq (g : RawLayout) (ps : List (List Nat × List Nat)) :
    ps.foldl (fun h p => WidthPaper.Emitter.rectangle h p.1 p.2) g =
      appendFields g (3*ps.length) (rectWrite g.n ps) [] := by
  induction ps generalizing g with
  | nil => apply raw_ext <;> simp [appendFields,rectWrite]
  | cons p ps ih =>
    obtain ⟨l,r⟩ := p
    simp only [List.foldl_cons,rectWrite]
    rw [ih,rect_eq]
    apply raw_ext
    · simp [appendFields,List.length_cons,Nat.mul_succ]
      omega
    · simp [appendFields,List.append_assoc]
    · simp [appendFields]
    · rfl

def bitRect (markers helpers : List Nat) (j : Nat) (b : Bool) :
    List Nat × List Nat :=
  ((markers.zipIdx.filter (fun (_,i) => i.testBit j == b)).map Prod.fst,
    (helpers.zipIdx.filter (fun (_,i) => i.testBit j != b)).map Prod.fst)

def bitRects (markers helpers : List Nat) (ticks : List Nat) :
    List (List Nat × List Nat) :=
  ticks.flatMap (fun j => [bitRect markers helpers j false,bitRect markers helpers j true])

@[simp] theorem bitRects_length (markers helpers : List Nat) (ticks : List Nat) :
    (bitRects markers helpers ticks).length = 2*ticks.length := by
  induction ticks with
  | nil => rfl
  | cons j js ih => simp [bitRects] at ih ⊢; omega

open private WidthPaper.Emitter.rectangle from FunctionalEmitter in
theorem bit_fold (g : RawLayout) (markers helpers ticks : List Nat) :
    ticks.foldl (fun h j => [false,true].foldl (fun a b =>
      let p := bitRect markers helpers j b
      WidthPaper.Emitter.rectangle a p.1 p.2) h) g =
    (bitRects markers helpers ticks).foldl (fun h p =>
      WidthPaper.Emitter.rectangle h p.1 p.2) g := by
  induction ticks generalizing g with
  | nil => rfl
  | cons j js ih =>
    simp only [List.foldl_cons,bitRects,List.flatMap_cons,List.cons_append,List.nil_append]
    exact ih _

def outerEdges (start top r : Nat) : List RawEdge :=
  (List.range r).flatMap fun i =>
    ((List.range top).filter fun j => j != start+i).map fun j => positiveEdge j (top+i)

open private WidthPaper.Emitter.edge from FunctionalEmitter in
private theorem outerRow (g : RawLayout) (start top i : Nat) (js : List Nat) :
    js.foldl (fun h j => if j == start+i then h else WidthPaper.Emitter.edge h j (top+i)) g =
      ((js.filter fun j => j != start+i).foldl (fun h j =>
        WidthPaper.Emitter.edge h j (top+i)) g) := by
  induction js generalizing g with
  | nil => rfl
  | cons j js ih =>
    by_cases h : j = start+i
    · simpa [h] using ih g
    · simpa [h] using ih (WidthPaper.Emitter.edge g j (top+i))

open private WidthPaper.Emitter.edge from FunctionalEmitter in
theorem outer_fold (g : RawLayout) (start top : Nat) (is : List Nat) :
    let x := is.foldl (fun g i => (List.range top).foldl
      (fun h j => if j == start+i then h else WidthPaper.Emitter.edge h j (top+i)) g) g
    x.n = g.n ∧ x.k = g.k ∧ x.bags = g.bags ∧
      x.edges.toList = g.edges.toList ++ is.flatMap (fun i =>
        ((List.range top).filter fun j => j != start+i).map fun j => positiveEdge j (top+i)) := by
  induction is generalizing g with
  | nil => simp
  | cons i is ih =>
    simp only [List.foldl_cons,List.flatMap_cons]
    rw [outerRow]
    let a := (List.range top).filter fun j => j != start+i
    let b := a.foldl (fun h j => WidthPaper.Emitter.edge h j (top+i)) g
    obtain ⟨hn,hk,hb,he⟩ := edgeFold a g (fun j => (j,top+i))
    obtain ⟨h'n,h'k,h'b,h'e⟩ := ih b
    refine ⟨h'n.trans hn,h'k.trans hk,h'b.trans hb,?_⟩
    rw [h'e,he,List.append_assoc]

#print axioms rect_fold_eq
#print axioms outer_fold

end WidthPaper.FinalTail
