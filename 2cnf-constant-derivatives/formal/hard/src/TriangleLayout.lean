import Encoding
import Mathlib.Data.Finset.Max
import Mathlib.Data.List.FinRange

namespace WidthPaper.Emitter

structure ClosedSpan (h : Nat) where
  first : Fin h
  last : Fin h
  ordered : first ≤ last

def ClosedSpan.Contains (s : ClosedSpan h) (t : Fin h) : Prop :=
  s.first ≤ t ∧ t ≤ s.last

instance (s : ClosedSpan h) (t : Fin h) : Decidable (s.Contains t) :=
  inferInstanceAs (Decidable (s.first ≤ t ∧ t ≤ s.last))

def intervalBag (span : Fin n → ClosedSpan h) (t : Fin h) : List (Fin n) :=
  (List.finRange n).filter (fun v => decide ((span v).Contains t))

@[simp] theorem intervalBag_mem (span : Fin n → ClosedSpan h) (t : Fin h) (v : Fin n) :
    v ∈ intervalBag span t ↔ (span v).Contains t := by
  simp [intervalBag]

def spanInstance (span : Fin n → ClosedSpan h)
    (edges : List (Literal n × Literal n)) (budget : Nat) : PathInstance :=
  ⟨n, edges, budget, List.ofFn (intervalBag span)⟩

@[simp] theorem span_bag_length (span : Fin n → ClosedSpan h)
    (cs : List (Literal n × Literal n)) (k : Nat) :
    (spanInstance span cs k).bags.length = h := by
  simp [spanInstance]

theorem span_bag_card (span : Fin n → ClosedSpan h)
    (cs : List (Literal n × Literal n)) (k : Nat) :
    ∀ b ∈ (spanInstance span cs k).bags, b.length ≤ n := by
  intro b hb
  obtain ⟨t,rfl⟩ := List.mem_ofFn.mp hb
  simpa only [intervalBag,List.length_finRange] using
    (List.length_filter_le (fun v => decide ((span v).Contains t)) (List.finRange n))

/-- Construct actual bags from computed intervals. The only edge condition
is an overlap of two intervals per clause. -/
theorem span_valid {span : Fin n → ClosedSpan h} {edges : List (Literal n × Literal n)}
    {budget : Nat}
    (host : ∀ e ∈ edges, ∃ t, (span e.1.index).Contains t ∧ (span e.2.index).Contains t) :
    (spanInstance span edges budget).ValidPath := by
  have hm (t : Fin ((List.ofFn (intervalBag span)).length)) (v : Fin n) :
      v ∈ (List.ofFn (intervalBag span)).get t ↔ (span v).Contains (Fin.cast (by simp) t) := by
    simp
    rfl
  constructor
  · intro v
    let t : Fin ((List.ofFn (intervalBag span)).length) := Fin.cast (by simp) (span v).first
    exact ⟨t, (hm t v).mpr ⟨le_rfl,(span v).ordered⟩⟩
  constructor
  · intro e he
    obtain ⟨t,hl,hr⟩ := host e he
    let j : Fin ((List.ofFn (intervalBag span)).length) := Fin.cast (by simp) t
    exact ⟨j,(hm j e.1.index).mpr hl,(hm j e.2.index).mpr hr⟩
  · intro v i j k hij hjk hi hk
    apply (hm j v).mpr
    have hi' := (hm i v).mp hi
    have hk' := (hm k v).mp hk
    have hij' : Fin.cast (by simp : (List.ofFn (intervalBag span)).length = h) i ≤
        Fin.cast (by simp : (List.ofFn (intervalBag span)).length = h) j := hij
    have hjk' : Fin.cast (by simp : (List.ofFn (intervalBag span)).length = h) j ≤
        Fin.cast (by simp : (List.ofFn (intervalBag span)).length = h) k := hjk
    exact ⟨hi'.1.trans hij', hjk'.trans hk'.2⟩

abbrev WireCNF (w : Nat) := List (List (Literal w))

private def clauseTime (j : Fin c) : Fin (c+w) := j.castLE (Nat.le_add_right c w)

private def fallback (i : Fin w) : Fin (c+w) := ⟨c+i.val, by have := i.isLt; omega⟩

private def hits (F : WireCNF w) (i : Fin w) : Finset (Fin (F.length+w)) :=
  (Finset.univ.filter (fun j : Fin F.length => (F.get j).any (fun l => l.index == i))).map
    ⟨clauseTime, by intro a b h; exact Fin.ext (congrArg (fun j : Fin (F.length+w) => j.val) h)⟩

def actualUses (F : WireCNF w) (i : Fin w) : Finset (Fin (F.length+w)) :=
  if (hits F i).Nonempty then hits F i else {fallback i}

theorem actualUses_nonempty (F : WireCNF w) (i : Fin w) : (actualUses F i).Nonempty := by
  unfold actualUses
  split <;> simp_all

def wireSpan (F : WireCNF w) (i : Fin w) : ClosedSpan (F.length+w) :=
  ⟨(actualUses F i).min' (actualUses_nonempty F i),
    (actualUses F i).max' (actualUses_nonempty F i),
    Finset.min'_le_max' _ _⟩

theorem wireSpan_at_clause (F : WireCNF w) (j : Fin F.length) {l : Literal w} (hl : l ∈ F.get j) :
    (wireSpan F l.index).Contains (clauseTime (w := w) j) := by
  have hm : clauseTime (w := w) j ∈ hits F l.index := by
    apply Finset.mem_map.mpr
    refine ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩,rfl⟩
    exact List.any_eq_true.mpr ⟨l,hl,beq_self_eq_true _⟩
  have ht : clauseTime (w := w) j ∈ actualUses F l.index := by
    have hex : (hits F l.index).Nonempty := ⟨_,hm⟩
    simpa [actualUses, hex] using hm
  exact ⟨Finset.min'_le _ _ ht, Finset.le_max' _ _ ht⟩

private def wireBlock (i : Fin w) : Fin (w+c) := i.castLE (Nat.le_add_right w c)

private def clauseBlock (j : Fin c) : Fin (w+c) := ⟨w+j.val, by have := j.isLt; omega⟩

private def site (g : Fin (w+c)) (p : Fin 3) : Fin (3*(w+c)) :=
  ⟨3*g.val+p.val, by have := g.isLt; have := p.isLt; omega⟩

private def block (v : Fin (3*(w+c))) : Fin (w+c) :=
  ⟨v.val/3, by have := v.isLt; omega⟩

@[simp] private theorem block_site (g : Fin (w+c)) (p : Fin 3) :
    block (site g p) = g := by
  apply Fin.ext
  change (3*g.val+p.val)/3 = g.val
  have := p.isLt
  omega

def blockSpan (F : WireCNF w) (g : Fin (w+F.length)) : ClosedSpan (F.length+w) :=
  if h : g.val < w then wireSpan F ⟨g.val,h⟩
  else
    let t := clauseTime (w := w) ⟨g.val-w, by have := g.isLt; omega⟩
    ⟨t,t,le_rfl⟩

@[simp] private theorem blockSpan_wire (F : WireCNF w) (i : Fin w) :
    blockSpan F (wireBlock (c := F.length) i) = wireSpan F i := by
  simp [blockSpan, wireBlock, i.isLt]

@[simp] private theorem blockSpan_clause (F : WireCNF w) (j : Fin F.length) :
    (blockSpan F (clauseBlock (w := w) j)).Contains (clauseTime (w := w) j) := by
  have h : ¬ w+j.val < w := by omega
  simp [blockSpan, clauseBlock, h, ClosedSpan.Contains]

private def pair (u v : Fin n) : Literal n × Literal n := (⟨u,true⟩,⟨v,true⟩)

private def triangle (g : Fin (w+c)) : List (Literal (3*(w+c)) × Literal (3*(w+c))) :=
  [pair (site g 0) (site g 1), pair (site g 0) (site g 2), pair (site g 1) (site g 2)]

private def cross (F : WireCNF w) (j : Fin F.length) :
    List (Literal (3*(w+F.length)) × Literal (3*(w+F.length))) :=
  (F.get j).map fun l => pair (site (wireBlock l.index) (if l.sign then 1 else 0))
    (site (clauseBlock j) 0)

def triangleClauses (F : WireCNF w) :
    List (Literal (3*(w+F.length)) × Literal (3*(w+F.length))) :=
  (List.finRange (w+F.length)).flatMap triangle ++ (List.finRange F.length).flatMap (cross F)

/-- Executable numeric wire/private triangles and their supplied path bags.
One subevent per clause suffices for the layout. Unused wires get separate
single-wire events. -/
def triangleInstance (F : WireCNF w) (k : Nat) : PathInstance :=
  spanInstance (fun v => blockSpan F (block v)) (triangleClauses F) k

theorem triangle_valid (F : WireCNF w) (k : Nat) : (triangleInstance F k).ValidPath := by
  apply span_valid
  intro e he
  rw [triangleClauses, List.mem_append] at he
  rcases he with ht | hx
  · obtain ⟨g,_,h⟩ := List.mem_flatMap.mp ht
    have hs : (blockSpan F g).Contains (blockSpan F g).first :=
      ⟨le_rfl,(blockSpan F g).ordered⟩
    simp only [triangle, List.mem_cons, List.mem_nil_iff, or_false] at h
    rcases h with rfl | rfl | rfl <;>
      exact ⟨_, by simpa only [pair,block_site] using hs, by simpa only [pair,block_site] using hs⟩
  · obtain ⟨j,_,hj⟩ := List.mem_flatMap.mp hx
    obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hj
    refine ⟨clauseTime (w := w) j, ?_, ?_⟩
    · simpa only [pair, block_site, blockSpan_wire] using wireSpan_at_clause F j hl
    · simpa only [pair, block_site] using blockSpan_clause F j

theorem triangle_bag_size (F : WireCNF w) (k : Nat) :
    (triangleInstance F k).bags.length = F.length+w ∧
      ∀ b ∈ (triangleInstance F k).bags, b.length ≤ 3*(w+F.length) :=
  ⟨span_bag_length _ _ _, span_bag_card _ _ _⟩

theorem triangle_edge_count (F : WireCNF w) (k : Nat) :
    (triangleInstance F k).clauses.length = 3*(w+F.length) +
      ((List.finRange F.length).map fun j => (F.get j).length).sum := by
  have hx (l : List (Fin F.length)) :
      (l.flatMap (cross F)).length = (l.map fun j => (F.get j).length).sum := by
    induction l with
    | nil => rfl
    | cons j l ih => simp [cross, ih]
  have ht (l : List (Fin (w+F.length))) :
      (l.flatMap (triangle (w := w) (c := F.length))).length = 3*l.length := by
    induction l with
    | nil => rfl
    | cons g l ih =>
      simp [triangle, ih]
      omega
  simp [triangleInstance, spanInstance, triangleClauses, hx, ht]

/-- Verified structural construction followed by the actual serializer.
The next machine refinement must compute the field tape from the CNF. -/
theorem triangle_serializer (F : WireCNF w) (k : Nat) :
    let x := triangleInstance F k
    x.ValidPath ∧ ∃ t ≤ 6*x.word.length+2, (Program.primitive serializer).Runs (pathWire x) t x.word :=
  ⟨triangle_valid _ _, path_serializer _⟩

end WidthPaper.Emitter
