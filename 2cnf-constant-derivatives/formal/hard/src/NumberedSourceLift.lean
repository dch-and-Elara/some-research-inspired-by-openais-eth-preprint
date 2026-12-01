import SignedPrice

set_option autoImplicit false
set_option linter.unusedSectionVars false

open CopyParity CopyParity.CNF

namespace WidthPaper.SignedLift

/-- The literal endpoint pairs and bag memberships of the actual old
numbered instance. The order of the old clauses is retained here. -/
def oldEdges (x : PathInstance) : List (Fin x.n × Fin x.n) :=
  x.clauses.map fun c => (c.1.index,c.2.index)

def oldBagsOf (x : PathInstance) (i : Fin x.bags.length) : Finset (Fin x.n) :=
  (x.bags.get i).toFinset

theorem oldBagsOf_cover (x : PathInstance) (h : x.ValidPath) :
    TwoCNFWidth.Covers (fun u v => (u,v) ∈ oldEdges x) (oldBagsOf x) := by
  constructor
  · intro v
    obtain ⟨i,hi⟩ := h.1 v
    exact ⟨i,List.mem_toFinset.mpr hi⟩
  · intro u v he
    obtain ⟨c,hc,eq⟩ := List.mem_map.mp he
    obtain ⟨i,hl,hr⟩ := h.2.1 c hc
    have el : c.1.index = u := congrArg Prod.fst eq
    have er : c.2.index = v := congrArg Prod.snd eq
    exact ⟨i,List.mem_toFinset.mpr (el ▸ hl),List.mem_toFinset.mpr (er ▸ hr)⟩
  · intro v i j k hij hjk hi hk
    exact List.mem_toFinset.mpr (h.2.2 v i j k hij hjk
      (List.mem_toFinset.mp hi) (List.mem_toFinset.mp hk))

theorem oldEdges_loopless (x : PathInstance) (h : x.UnitFree) :
    ∀ e ∈ oldEdges x, e.1 ≠ e.2 := by
  intro e he
  obtain ⟨c,hc,rfl⟩ := List.mem_map.mp he
  exact h c hc

theorem oldEdges_nonempty (x : PathInstance) (h : x.clauses ≠ []) : oldEdges x ≠ [] := by
  intro eq
  apply h
  exact List.length_eq_zero_iff.mp (by simpa [oldEdges] using congrArg List.length eq)

private theorem fold_max_le {A : Type} (f : A → Nat) (xs : List A) (acc : Nat) :
    acc ≤ xs.foldl (fun z a => max z (f a)) acc := by
  induction xs generalizing acc with
  | nil => rfl
  | cons a tail ih => exact (le_max_left _ _).trans (ih _)

private theorem le_fold_max_of_mem {A : Type} (f : A → Nat) {xs : List A}
    {a : A} (ha : a ∈ xs) (acc : Nat) :
    f a ≤ xs.foldl (fun z a => max z (f a)) acc := by
  induction xs generalizing acc with
  | nil => simp at ha
  | cons u tl ih =>
    rcases List.mem_cons.mp ha with rfl | hm
    · exact (le_max_right _ _).trans (fold_max_le f tl _)
    · exact ih hm _

theorem oldBagsOf_bound (x : PathInstance) (i : Fin x.bags.length) :
    (oldBagsOf x i).card ≤ x.width+1 := by
  change (x.bags.get i).toFinset.card ≤ _
  have h := le_fold_max_of_mem List.length (List.get_mem x.bags i) 0
  have card := List.toFinset_card_le (x.bags.get i)
  unfold PathInstance.width
  omega

private theorem old_positive_formula (x : PathInstance) (positive : x.Positive) (target : Bit) :
    FormulaYes ((oldEdges x).map fun (u,v) => positiveClause u v) x.budget target ↔
      x.yes target := by
  rw [← formulaInstance_yes (Equiv.refl _) _ _ x.bags]
  have same :
      formulaInstance (Equiv.refl _) ((oldEdges x).map fun (u,v) => positiveClause u v)
        x.budget x.bags = x := by
    cases x with
    | mk n cs K bags =>
      simp only [formulaInstance,oldEdges,List.map_map,Function.comp_def,Equiv.refl_apply]
      congr 1
      · conv_rhs => rw [← List.map_id cs]
        apply List.map_congr_left
        intro c hc
        have sign := positive c hc
        rcases c with ⟨⟨l,a⟩,⟨r,b⟩⟩
        change a=true ∧ b=true at sign
        obtain ⟨rfl,rfl⟩ := sign
        rfl
      · change List.map (List.map id) bags = bags
        simp
  rw [same]

/-- Use the proved signed constructor on the positive instance returned by
the actual old word compiler, including its supplied numeric budget. -/
def liftNumbered (x : PathInstance) (path : x.ValidPath) (unit : x.UnitFree)
    (nonempty : x.clauses ≠ []) (g : Nat) (zero : Bool) : PathInstance :=
  emitSignedFromBags (oldEdges x) (oldBagsOf x) (oldBagsOf_cover x path)
    (oldEdges_loopless x unit) (oldEdges_nonempty x nonempty) (max 3 g) x.budget zero

theorem liftNumbered_exact (old : PathInstance) (path : old.ValidPath) (unit : old.UnitFree)
    (nonempty : old.clauses ≠ []) (positive : old.Positive) (g : Nat) (zero : Bool) :
    let x := liftNumbered old path unit nonempty g zero
    let B := fixedStride (max 3 g) *
      maxDegree (ordered (oldEdges old) (oldBagsOf old) (oldBagsOf_cover old path))
    x.ValidPath ∧ x.UnitFree ∧ x.Bipartite ∧ x.ReadAtMost 3 ∧ x.width ≤ 2*(old.width+1) ∧
    (∀ i, (polarityIds false x.clauses).count i=1 ∧ (polarityIds true x.clauses).count i≤2) ∧
    numericGirth x g ∧
    x.budget = (if zero then B*old.budget else old.n*B-old.n+old.budget) ∧
    (x.yes (if zero then 0 else 1) ↔ old.yes (if zero then 0 else 1)) := by
  obtain ⟨vp,un,bi,hr,w,pol,gir,k,_,_,sem,_⟩ := emitSignedFromBags_exact
    (oldEdges old) (oldBagsOf old) (oldBagsOf_cover old path)
    (oldEdges_loopless old unit) (oldEdges_nonempty old nonempty) (max 3 g) (le_max_left ..)
    old.budget (old.width+1) zero (oldBagsOf_bound old)
  refine ⟨vp,un,bi,hr,w,pol,?_,k,sem.trans (old_positive_formula old positive _)⟩
  intro n hn f inj adj
  exact (le_max_right 3 g).trans (gir n hn f inj adj)

theorem liftNumbered_meter (old : PathInstance) (path : old.ValidPath) (unit : old.UnitFree)
    (nonempty : old.clauses ≠ []) (g : Nat) (zero : Bool) :
    let x := liftNumbered old path unit nonempty g zero
    let B := fixedStride (max 3 g) *
      maxDegree (ordered (oldEdges old) (oldBagsOf old) (oldBagsOf_cover old path))
    let q := old.width+1
    let U := x.n+x.budget+x.clauses.length+x.bags.length+2*q+1
    let D := (4+4*(old.clauses.length+old.n*B)+(old.n*B+old.n+old.clauses.length)*(2*q+2)) *
      (2*(Nat.log 2 U+1)+1)
    x.word.length ≤ D ∧
      ∃ steps ≤ 6*D+2, (Program.primitive Emitter.serializer).Runs (Emitter.pathWire x) steps x.word := by
  simpa only [liftNumbered,oldEdges,List.length_map] using emitSignedFromBags_meter
    (oldEdges old) (oldBagsOf old) (oldBagsOf_cover old path)
    (oldEdges_loopless old unit) (oldEdges_nonempty old nonempty) (max 3 g) (le_max_left ..)
    old.budget (old.width+1) zero (oldBagsOf_bound old)

end WidthPaper.SignedLift

#print axioms WidthPaper.SignedLift.liftNumbered
#print axioms WidthPaper.SignedLift.liftNumbered_exact
#print axioms WidthPaper.SignedLift.liftNumbered_meter

