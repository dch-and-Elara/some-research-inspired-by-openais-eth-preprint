import CNFCompiler

namespace CNFCompiler

open Finset Crown
open scoped BigOperators

inductive Gate (W : Type*) where
  | const (v : Bool)
  | not (a : W)
  | and (a b : W)
  | xor (a b : W)

def Gate.eval (g : Gate W) (a : W → Bool) : Bool :=
  match g with
  | .const v => v
  | .not x => !a x
  | .and x y => a x && a y
  | .xor x y => Bool.xor (a x) (a y)

def Gate.scope [DecidableEq W] : Gate W → Finset W
  | .const _ => ∅
  | .not x => {x}
  | .and x y | .xor x y => {x,y}

theorem Gate.eval_congr [DecidableEq W] (g : Gate W) {a b : W → Bool}
    (h : ∀ w ∈ g.scope, a w = b w) : g.eval a = g.eval b := by
  cases g with
  | const v => rfl
  | not x => simp [Gate.eval, h x (by simp [Gate.scope])]
  | and x y => simp [Gate.eval, h x (by simp [Gate.scope]), h y (by simp [Gate.scope])]
  | xor x y => simp [Gate.eval, h x (by simp [Gate.scope]), h y (by simp [Gate.scope])]

/-- Topology is part of the gate type. Gate j can only read earlier gates. -/
abbrev Netlist (I : Type*) (m : ℕ) := (j : Fin m) → Gate (I ⊕ Fin j.val)

def liftWire {I : Type*} {m : ℕ} (j : Fin m) : I ⊕ Fin j.val → I ⊕ Fin m
  | .inl i => .inl i
  | .inr i => .inr ⟨i.val, i.isLt.trans j.isLt⟩

def trace (gates : Netlist I m) (inputs : I → Bool) (j : Fin m) : Bool :=
  (gates j).eval (Sum.elim inputs fun i =>
    trace gates inputs ⟨i.val, i.isLt.trans j.isLt⟩)
termination_by j.val

def consistent (gates : Netlist I m) (w : I ⊕ Fin m → Bool) : Prop :=
  ∀ j, w (.inr j) = (gates j).eval (w ∘ liftWire j)

theorem trace_consistent (gates : Netlist I m) (inputs : I → Bool) :
    consistent gates (Sum.elim inputs (trace gates inputs)) := by
  intro j
  change trace gates inputs j = _
  rw [trace]
  congr 1
  funext w
  cases w <;> rfl

theorem trace_unique (gates : Netlist I m) (inputs : I → Bool) (z : Fin m → Bool)
    (hz : consistent gates (Sum.elim inputs z)) : z = trace gates inputs := by
  funext j
  refine (measure (fun j : Fin m => j.val)).wf.induction (C := fun j => z j = trace gates inputs j) j ?_
  intro j ih
  rw [show z j = (gates j).eval ((Sum.elim inputs z) ∘ liftWire j) from hz j]
  rw [trace]
  congr 1
  funext w
  cases w with
  | inl i => rfl
  | inr i =>
    exact ih ⟨i.val, i.isLt.trans j.isLt⟩ i.isLt

abbrev GateRow [DecidableEq W] (g : Gate W) := {w // w ∈ g.scope} → Bool

def rowInput [DecidableEq W] (g : Gate W) (row : GateRow g) (w : W) : Bool :=
  if h : w ∈ g.scope then row ⟨w,h⟩ else false

abbrev GateClauseIndex [DecidableEq I] (gates : Netlist I m) :=
  ((j : Fin m) × GateRow (gates j)) ⊕ Unit

noncomputable instance gateClauseDecEq [DecidableEq I] (gates : Netlist I m) :
    DecidableEq (GateClauseIndex gates) := Classical.decEq _

noncomputable def rowClause [DecidableEq I] {m : ℕ} (j : Fin m)
    (g : Gate (I ⊕ Fin j.val)) (row : GateRow g) : Clause (I ⊕ Fin m) := by
  classical
  exact insert (Sum.inr j, g.eval (rowInput g row))
    (univ.image fun w : {w // w ∈ g.scope} => (liftWire j w.1, !row w))

/-- Ordinary signed CNF gate clauses, plus the output unit clause.
Repeated operands share one input position in GateRow. -/
noncomputable def gateCNF [DecidableEq I] (gates : Netlist I m) (out : I ⊕ Fin m) :
    GateClauseIndex gates → Clause (I ⊕ Fin m)
  | .inl ⟨j, row⟩ => rowClause j (gates j) row
  | .inr _ => {(out,true)}

theorem rowClause_iff [DecidableEq I] {m : ℕ} (j : Fin m)
    (g : Gate (I ⊕ Fin j.val)) (row : GateRow g) (a : I ⊕ Fin m → Bool) :
    ClauseHolds a (rowClause j g row) ↔
      a (Sum.inr j) = g.eval (rowInput g row) ∨
        ∃ w : {w // w ∈ g.scope}, a (liftWire j w.val) ≠ row w := by
  classical
  unfold ClauseHolds rowClause
  constructor
  · rintro ⟨l,hl,ht⟩
    have hl' := mem_insert.mp hl
    rcases hl' with rfl | hi
    · exact Or.inl (by simpa [litValue] using ht)
    · obtain ⟨w,_,rfl⟩ := mem_image.mp hi
      exact Or.inr ⟨w, by
        have hv : a (liftWire j w.val) = !row w := by simpa [litValue] using ht
        cases hw : row w <;> simp_all⟩
  · rintro (h | ⟨w,hw⟩)
    · exact ⟨_, mem_insert_self _ _, by simp [litValue,h]⟩
    · refine ⟨_, mem_insert_of_mem (mem_image.mpr ⟨w, mem_univ _, rfl⟩), ?_⟩
      cases he : row w <;> cases ha : a (liftWire j w.val) <;> simp_all [litValue]

theorem gateCNF_iff [DecidableEq I] (gates : Netlist I m) (out : I ⊕ Fin m)
    (a : I ⊕ Fin m → Bool) :
    CNFHolds a (gateCNF gates out) ↔ consistent gates a ∧ a out = true := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · intro j
      let row : GateRow (gates j) := fun w => a (liftWire j w.val)
      have hr := (rowClause_iff j (gates j) row a).mp (h (.inl ⟨j,row⟩))
      have hv : (gates j).eval (rowInput (gates j) row) = (gates j).eval (a ∘ liftWire j) :=
        Gate.eval_congr _ (by intro w hw; simp [rowInput, hw, row])
      rcases hr with hval | ⟨w,hw⟩
      · exact hval.trans hv
      · exact (hw rfl).elim
    · simpa [gateCNF, ClauseHolds, litValue] using h (.inr ())
  · rintro ⟨hc,ho⟩ i
    rcases i with ⟨j,row⟩ | ⟨⟩
    · apply (rowClause_iff j (gates j) row a).mpr
      by_cases hr : ∃ w : {w // w ∈ (gates j).scope}, a (liftWire j w.val) ≠ row w
      · exact Or.inr hr
      · push_neg at hr
        refine Or.inl ((hc j).trans (Gate.eval_congr _ ?_))
        intro w hw
        simpa [rowInput,hw] using hr ⟨w,hw⟩
    · simpa [gateCNF,ClauseHolds,litValue] using ho

/-- Summing the signed CNF over gate wires has exactly the circuit truth value. -/
theorem gateCNF_projection [DecidableEq I] (gates : Netlist I m) (out : I ⊕ Fin m)
    (inputs : I → Bool) :
    (∑ z : Fin m → Bool, @bit (CNFHolds (Sum.elim inputs z) (gateCNF gates out))
      (Classical.propDecidable _)) = b (Sum.elim inputs (trace gates inputs) out) := by
  classical
  rw [sum_eq_single_of_mem (trace gates inputs) (mem_univ _)]
  · unfold b bit
    have h := gateCNF_iff gates out (Sum.elim inputs (trace gates inputs))
    rw [h]
    simp only [trace_consistent, true_and]
  · intro z _ hz
    exact if_neg (fun h => hz (trace_unique gates inputs z ((gateCNF_iff gates out _).mp h).1))

/-- Genuine finite graph compiler, with the Appendix A.1 sum over all hidden sites. -/
theorem compiled_netlist_projection [Fintype I] [DecidableEq I]
    (gates : Netlist I m) (out : I ⊕ Fin m) (inputs : I → Bool) :
    (∑ z : Fin m → Bool, ∑ e : GateClauseIndex gates → Bool,
      ∑ neg : Wire (I ⊕ Fin m) (GateClauseIndex gates) → Bool,
      ∑ eta : Wire (I ⊕ Fin m) (GateClauseIndex gates) → Bool,
      truth (positiveEdges (gateCNF gates out))
        (trueSet (assign (Sum.elim (Sum.elim inputs z) e) neg eta))) =
      b (Sum.elim inputs (trace gates inputs) out) := by
  classical
  simp_rw [positiveEdges_projection]
  exact gateCNF_projection gates out inputs

end CNFCompiler
