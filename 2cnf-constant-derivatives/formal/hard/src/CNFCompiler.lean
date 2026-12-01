import CrownParity

namespace CNFCompiler

open Finset Crown
open scoped BigOperators

abbrev Literal (V : Type*) := V × Bool
abbrev Clause (V : Type*) := Finset (Literal V)
abbrev Wire (V C : Type*) := V ⊕ C
abbrev Vertex (V C : Type*) := Wire V C × Fin 3

def litValue (a : V → Bool) (l : Literal V) : Bool := a l.1 == l.2

def ClauseHolds (a : V → Bool) (B : Clause V) : Prop :=
  ∃ l ∈ B, litValue a l = true

def CNFHolds (a : V → Bool) (clauses : C → Clause V) : Prop :=
  ∀ i, ClauseHolds a (clauses i)

def b (x : Bool) : Bit := if x then 1 else 0

theorem b_and (x y : Bool) : b (x && y) = b x * b y := by
  cases x <;> cases y <;> simp [b]

theorem b_ne_zero (x : Bool) : b x ≠ 0 ↔ x = true := by cases x <;> simp [b]

theorem prod_b (s : Finset I) (f : I → Bool) :
    (∏ i ∈ s, b (f i)) = @bit (∀ i ∈ s, f i = true) (Classical.propDecidable _) := by
  classical
  by_cases h : ∀ i ∈ s, f i = true
  · simp only [bit, if_pos h]
    exact prod_eq_one fun i hi => by simp [b, h i hi]
  · push_neg at h
    obtain ⟨i, hi, hz⟩ := h
    rw [prod_eq_zero hi (by cases hf : f i <;> simp_all [b])]
    exact (if_neg (fun hh => hz (hh i hi))).symm

def terminal (x : Wire V C) (sign : Bool) : Vertex V C :=
  (x, if sign then 0 else 1)

noncomputable def triEdges (x : Wire V C) : Finset (Vertex V C × Vertex V C) := by
  classical
  exact {((x,0),(x,1)), ((x,0),(x,2)), ((x,1),(x,2))}

def clauseEdge (i : C) (l : Literal V) : Vertex V C × Vertex V C :=
  (terminal (Sum.inl l.1) (!l.2), (Sum.inr i,0))

noncomputable def positiveEdges [Fintype V] [Fintype C] (clauses : C → Clause V) :
    Finset (Vertex V C × Vertex V C) := by
  classical
  exact (univ.biUnion triEdges) ∪ (univ.biUnion fun i => (clauses i).image (clauseEdge i))

@[simp] theorem mem_positiveEdges [Fintype V] [Fintype C] (clauses : C → Clause V)
    (e : Vertex V C × Vertex V C) :
    e ∈ positiveEdges clauses ↔ (∃ w, e ∈ triEdges w) ∨ ∃ i l, l ∈ clauses i ∧ clauseEdge i l = e := by
  classical
  simp [positiveEdges]

theorem positiveEdges_distinct [Fintype V] [Fintype C] (clauses : C → Clause V) :
    DistinctEdges (positiveEdges clauses) := by
  classical
  rintro e he
  rcases (mem_positiveEdges clauses e).mp he with ⟨w,hw⟩ | ⟨i,l,_,rfl⟩
  · simp [triEdges] at hw
    rcases hw with rfl | rfl | rfl <;> simp
  · simp [clauseEdge, terminal]

def triangle (x y z : Bool) : Bool := (x || y) && (x || z) && (y || z)

private theorem triangle_parity (x y : Bool) :
    (∑ z : Bool, b (triangle x y z)) = b (x != y) := by
  cases x <;> cases y <;> simp [triangle, b]
  decide

def assign (a neg eta : Wire V C → Bool) (v : Vertex V C) : Bool :=
  if v.2 = 0 then a v.1 else if v.2 = 1 then neg v.1 else eta v.1

noncomputable def trueSet {A : Type*} [Fintype A] (f : A → Bool) : Finset A :=
  univ.filter fun x => f x = true

@[simp] theorem mem_trueSet {A : Type*} [Fintype A] (f : A → Bool) (x : A) :
    x ∈ trueSet f ↔ f x = true := by simp [trueSet]

noncomputable def clauseValue (clauses : C → Clause V) (i : C)
    (a neg : Wire V C → Bool) : Bit :=
  ∏ l ∈ clauses i, b ((if l.2 then neg (Sum.inl l.1) else a (Sum.inl l.1)) || a (Sum.inr i))

theorem truth_positiveEdges [Fintype V] [Fintype C] (clauses : C → Clause V)
    (a neg eta : Wire V C → Bool) :
    truth (positiveEdges clauses) (trueSet (assign a neg eta)) =
      (∏ w, b (triangle (a w) (neg w) (eta w))) * ∏ i, clauseValue clauses i a neg := by
  classical
  have htruth : Satisfies (positiveEdges clauses) (trueSet (assign a neg eta)) ↔
      (∀ w, triangle (a w) (neg w) (eta w) = true) ∧
      (∀ i l, l ∈ clauses i →
        ((if l.2 then neg (Sum.inl l.1) else a (Sum.inl l.1)) || a (Sum.inr i)) = true) := by
    constructor
    · intro h
      constructor
      · intro w
        have hx (e) (he : e ∈ triEdges w) := h e ((mem_positiveEdges clauses e).mpr (Or.inl ⟨w,he⟩))
        have h01 := hx ((w,0),(w,1)) (by simp [triEdges])
        have h02 := hx ((w,0),(w,2)) (by simp [triEdges])
        have h12 := hx ((w,1),(w,2)) (by simp [triEdges])
        simpa [triangle, assign, Bool.or_eq_true] using And.intro (And.intro h01 h02) h12
      · intro i l hl
        have hx := h (clauseEdge i l) ((mem_positiveEdges clauses _).mpr (Or.inr ⟨i,l,hl,rfl⟩))
        cases hb : l.2 <;> simpa [clauseEdge, terminal, assign, hb, Bool.or_eq_true] using hx
    · rintro ⟨ht,hc⟩ e he
      rcases (mem_positiveEdges clauses e).mp he with ⟨w,hw⟩ | ⟨i,l,hl,rfl⟩
      · have htri := ht w
        simp only [triangle, Bool.and_eq_true, Bool.or_eq_true] at htri
        simp [triEdges] at hw
        rcases hw with rfl | rfl | rfl
        · simpa [assign] using htri.1.1
        · simpa [assign] using htri.1.2
        · simpa [assign] using htri.2
      · cases hb : l.2 <;> simpa [clauseEdge, terminal, assign, hb, Bool.or_eq_true] using hc i l hl
  have hC (i : C) : clauseValue clauses i a neg =
    @bit (∀ l ∈ clauses i, ((if l.2 then neg (Sum.inl l.1) else a (Sum.inl l.1)) || a (Sum.inr i)) = true)
      (Classical.propDecidable _) := prod_b _ _
  simp_rw [hC]
  unfold truth
  rw [htruth]
  by_cases ht : ∀ w, triangle (a w) (neg w) (eta w) = true
  · have hP : (∏ w, b (triangle (a w) (neg w) (eta w))) = 1 :=
      prod_eq_one fun w _ => by rw [ht w]; rfl
    rw [hP, one_mul]
    by_cases hc : ∀ i l, l ∈ clauses i →
        ((if l.2 then neg (Sum.inl l.1) else a (Sum.inl l.1)) || a (Sum.inr i)) = true
    · unfold bit
      rw [if_pos ⟨ht,hc⟩]
      exact (prod_eq_one (fun i _ => if_pos (hc i))).symm
    · have hnot := hc
      push_neg at hc
      obtain ⟨i,l,hl,hn⟩ := hc
      have hi : ¬∀ l ∈ clauses i,
          ((if l.2 then neg (Sum.inl l.1) else a (Sum.inl l.1)) || a (Sum.inr i)) = true :=
        fun h => hn (h _ hl)
      unfold bit
      rw [if_neg (fun h => hnot h.2), prod_eq_zero (mem_univ i) (if_neg hi)]
  · have hnot := ht
    push_neg at ht
    obtain ⟨w,hw⟩ := ht
    have hP : (∏ w, b (triangle (a w) (neg w) (eta w))) = 0 :=
      prod_eq_zero (mem_univ w) (by cases he : triangle (a w) (neg w) (eta w) <;> simp_all [b])
    unfold bit
    rw [if_neg (fun h => hnot h.1), hP, zero_mul]

theorem contract_triangles [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C]
    (clauses : C → Clause V) (a : Wire V C → Bool) :
    (∑ neg : Wire V C → Bool, ∑ eta : Wire V C → Bool,
      truth (positiveEdges clauses) (trueSet (assign a neg eta))) =
      ∏ i, clauseValue clauses i a (fun w => !a w) := by
  classical
  simp_rw [truth_positiveEdges, ← Finset.sum_mul]
  have hsum (neg : Wire V C → Bool) :
      (∑ eta : Wire V C → Bool, ∏ w, b (triangle (a w) (neg w) (eta w))) =
        ∏ w, b (a w != neg w) := by
    rw [← Fintype.prod_sum (fun w z => b (triangle (a w) (neg w) z))]
    simp_rw [triangle_parity]
  simp_rw [hsum]
  rw [sum_eq_single_of_mem (fun w => !a w) (mem_univ _)]
  · have h (w : Wire V C) : b (a w != !a w) = 1 := by cases a w <;> decide
    rw [prod_eq_one (fun w _ => h w), one_mul]
  · intro neg _ hneg
    have hn : ∃ w, neg w ≠ !a w := by
      by_contra! h
      exact hneg (funext h)
    obtain ⟨w,hw⟩ := hn
    have hz : b (a w != neg w) = 0 := by
      cases ha : a w <;> cases hb : neg w <;> simp_all [b]
    rw [prod_eq_zero (mem_univ w) hz, zero_mul]

private theorem contract_one_clause [DecidableEq V] (B : Clause V) (a : V → Bool) :
    (∑ z : Bool, ∏ l ∈ B, b (!(litValue a l) || z)) =
      @bit (ClauseHolds a B) (Classical.propDecidable _) := by
  classical
  have h1 : (∏ l ∈ B, b (!(litValue a l) || true)) = 1 := by simp [b]
  rw [Fintype.sum_bool, h1]
  by_cases h : ClauseHolds a B
  · obtain ⟨l,hl,hv⟩ := h
    have hzero : (∏ l ∈ B, b (!(litValue a l) || false)) = 0 :=
      prod_eq_zero hl (by simp [hv,b])
    rw [hzero]
    exact (by simp [bit, show ClauseHolds a B from ⟨l,hl,hv⟩])
  · have hz (l) (hl : l ∈ B) : litValue a l = false := by
      cases he : litValue a l
      · rfl
      · exact (h ⟨l,hl,he⟩).elim
    have ha : (∏ l ∈ B, b (!(litValue a l) || false)) = 1 :=
      prod_eq_one fun l hl => by simp [hz l hl,b]
    rw [ha]
    show (1 : Bit) + 1 = @bit (ClauseHolds a B) (Classical.propDecidable _)
    rw [show @bit (ClauseHolds a B) (Classical.propDecidable _) = 0 from if_neg h]
    decide

/-- Appendix A.1 as a pointwise identity for the actual generated positive graph.
The fixed bits are a. The three sums range over clause bits, complements and
triangle witnesses. Clauses may be empty or contain both signs of a variable. -/
theorem positiveEdges_projection [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C]
    (clauses : C → Clause V) (a : V → Bool) :
    (∑ e : C → Bool, ∑ neg : Wire V C → Bool, ∑ eta : Wire V C → Bool,
      truth (positiveEdges clauses) (trueSet (assign (Sum.elim a e) neg eta))) =
      @bit (CNFHolds a clauses) (Classical.propDecidable _) := by
  classical
  simp_rw [contract_triangles, clauseValue]
  have hterm (l : Literal V) (z : Bool) :
      b ((if l.2 then !a l.1 else a l.1) || z) = b (!(litValue a l) || z) := by
    cases hl : l.2 <;> cases ha : a l.1 <;> simp [litValue, hl, ha]
  simp only [Sum.elim_inl, Sum.elim_inr, hterm]
  rw [← Fintype.prod_sum (fun i z => ∏ l ∈ clauses i, b (!(litValue a l) || z))]
  simp_rw [contract_one_clause]
  by_cases h : CNFHolds a clauses
  · unfold bit
    rw [if_pos h]
    exact prod_eq_one fun i _ => if_pos (h i)
  · change ¬ ∀ i, ClauseHolds a (clauses i) at h
    push_neg at h
    obtain ⟨i,hi⟩ := h
    rw [prod_eq_zero (mem_univ i) (show @bit (ClauseHolds a (clauses i))
      (Classical.propDecidable _) = 0 from if_neg hi)]
    exact (if_neg (fun hh : CNFHolds a clauses => hi (hh i))).symm

end CNFCompiler
