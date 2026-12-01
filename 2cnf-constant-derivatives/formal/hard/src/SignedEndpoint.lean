import RoutedGirth
import SemanticBridge
import Encoding

set_option autoImplicit false
set_option linter.unusedSectionVars false

open CopyParity CopyParity.CNF CNFLayout

namespace WidthPaper.SignedLift

variable {V : Type} [DecidableEq V] [Fintype V] {L T n : Nat}

theorem walk_bag_sizes (e : CycleCopy V L ≃ Fin n) (F : Formula (CycleCopy V L))
    (W : Walk V L T) (K q : Nat) (active : Fin T → Finset V)
    (live : ∀ t v, W.enter v 0 ≤ t → t ≤ W.close v → v ∈ active t)
    (oldWidth : ∀ t, (active t).card ≤ q) :
    ∀ b ∈ (formulaInstance e F K (walkBags W)).bags, b.length ≤ 2*q+1 := by
  intro b hb
  obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hb
  obtain ⟨t,rfl⟩ := List.mem_ofFn.mp hc
  simpa only [List.length_map, Finset.length_toList] using
    (port_bag_card W t (active t) (live t)).trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ (oldWidth t)) 1)

private theorem fold_max_bound {α : Type} (size : α → Nat) (xs : List α) (acc q : Nat)
    (base : acc ≤ q) (bounded : ∀ x ∈ xs, size x ≤ q) :
    xs.foldl (fun k a => max k (size a)) acc ≤ q := by
  induction xs generalizing acc with
  | nil => exact base
  | cons x xs ih =>
    exact ih _ (max_le base (bounded x (by simp))) (fun y hy => bounded y (List.mem_cons_of_mem _ hy))

theorem width_of_same_walk (e : CycleCopy V L ≃ Fin n) (F : Formula (CycleCopy V L))
    (W : Walk V L T) (K q : Nat) (active : Fin T → Finset V)
    (live : ∀ t v, W.enter v 0 ≤ t → t ≤ W.close v → v ∈ active t)
    (oldWidth : ∀ t, (active t).card ≤ q) :
    (formulaInstance e F K (walkBags W)).width ≤ 2*q := by
  have h := fold_max_bound List.length (formulaInstance e F K (walkBags W)).bags 0 (2*q+1)
    (by omega) (walk_bag_sizes e F W K q active live oldWidth)
  unfold PathInstance.width
  omega

theorem unit_free_bipartite (e : CycleCopy V L ≃ Fin n) (ports : List (PortEdge V L))
    (B : List (List (CycleCopy V L))) (K : Nat) (even : (L+1)%2=0)
    (opposite : ∀ p ∈ ports, p.1.2.val%2=0 ∧ p.2.2.val%2=1) :
    let x := formulaInstance e (portCycleFormula ports) K B
    x.UnitFree ∧ x.Bipartite := by
  dsimp only
  have colors : ∀ u v, ClauseEdge (portCycleFormula ports) u v → u.2.val%2 ≠ v.2.val%2 :=
    signed_bipartite ports even opposite
  constructor
  · intro c hc eq
    obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hc
    exact colors _ _ ⟨d,hd,rfl,rfl⟩
      (congrArg (fun z : CycleCopy V L => z.2.val%2) (e.injective eq))
  · refine ⟨fun v => decide ((e.symm v).2.val%2=0),?_⟩
    intro c hc eq
    obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hc
    simp only [Equiv.symm_apply_apply] at eq
    apply colors _ _ ⟨d,hd,rfl,rfl⟩
    have h1 := Nat.mod_lt d.1.1.2.val (by decide : 0 < 2)
    have h2 := Nat.mod_lt d.2.1.2.val (by decide : 0 < 2)
    by_cases ha : d.1.1.2.val%2=0 <;> by_cases hb : d.2.1.2.val%2=0 <;> simp_all

/-- The formula tested for parity and serialized below uses exactly the
same routed clauses, numeric budget and walk bags. -/
noncomputable def path (e : CycleCopy V L ≃ Fin n) (ports : List (PortEdge V L))
    (W : Walk V L T) (K : Nat) (zero : Bool) : PathInstance :=
  signedInstance e ports (walkBags W) K zero

theorem routed_path_and_cost
    (old : List (V × V)) (nonempty : old ≠ []) {s Δ : Nat}
    (stride : 2 ≤ s) (fits : ∀ v, degree old v ≤ Δ) (size : L+1 = block s Δ)
    (even : s%2=0) (g : Nat) (hg : 3 ≤ g) (gstride : g+1 ≤ s) (gblock : g+1 ≤ L+1)
    (e : CycleCopy V L ≃ Fin n) (W : Walk V L T) (K q : Nat) (zero : Bool)
    (hosts : ∀ p ∈ routes old stride fits size, ∃ t, Alive W t p.1 ∧ Alive W t p.2)
    (active : Fin T → Finset V)
    (live : ∀ t v, W.enter v 0 ≤ t → t ≤ W.close v → v ∈ active t)
    (oldWidth : ∀ t, (active t).card ≤ q) :
    let ports := routes old stride fits size
    let F := portCycleFormula ports
    let x := path e ports W K zero
    x.ValidPath ∧ x.UnitFree ∧ x.Bipartite ∧ x.width ≤ 2*q ∧
    (∀ v : CycleCopy V L, (polarity false F).count v=1 ∧ (polarity true F).count v≤2) ∧
    HasGirthAtLeast F g ∧
    x.budget = (if zero then (L+1)*K else Fintype.card V*(L+1)-Fintype.card V+K) ∧
    x.clauses.length = old.length + Fintype.card V*(L+1) ∧ x.bags.length=T ∧
    (x.yes (if zero then 0 else 1) ↔
      FormulaYes (old.map (fun (u,v) => positiveClause u v)) K (if zero then 0 else 1)) ∧
    (∃ steps ≤ 6*x.word.length+2,
      (Program.primitive Emitter.serializer).Runs (Emitter.pathWire x) steps x.word) := by
  let ports := routes old stride fits size
  let F := portCycleFormula ports
  let x := path e ports W K zero
  have evenCycle : (L+1)%2=0 := by simp [size, block, Nat.mul_mod, even]
  have sides : ∀ p ∈ ports, p.1.2.val%2=0 ∧ p.2.2.val%2=1 := by
    intro p hp
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hp
    exact ⟨route_parity old stride fits size even i false, route_parity old stride fits size even i true⟩
  have nonemptyRoutes : ports ≠ [] := by
    intro hn
    have eq := congrArg List.length hn
    have h : old.length=0 := by simpa [ports,routes] using eq
    exact nonempty (List.length_eq_zero_iff.mp h)
  have colours := unit_free_bipartite e ports (walkBags W) x.budget evenCycle sides
  have semantic : x.yes (if zero then 0 else 1) ↔
      FormulaYes (old.map (fun (u,v) => positiveClause u v)) K (if zero then 0 else 1) := by
    rw [← originalClauses_routes old stride fits size]
    cases zero
    · exact signedInstance_one_iff e ports nonemptyRoutes (walkBags W) K
    · exact signedInstance_zero_iff e ports nonemptyRoutes (walkBags W) K
  refine ⟨signedInstance_validPath e ports W K zero hosts, colours.1,colours.2,
    width_of_same_walk e F W x.budget q active live oldWidth,
    signed_read_three ports (endpoints_nodup old stride fits size),
    routed_girth old stride fits size g hg gstride gblock,rfl,?_,?_,semantic,
    Emitter.path_serializer x⟩
  · change (F.map _).length = _
    rw [List.length_map, emitted_clause_count ports F (List.Perm.refl F)]
    simp [ports, routes]
  · simp [path,signedInstance,formulaInstance,walkBags]

#print axioms width_of_same_walk
#print axioms unit_free_bipartite
#print axioms routed_path_and_cost

end WidthPaper.SignedLift


