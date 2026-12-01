import ConstantDerivativeCorollaries
import MinimumBudgetMachine
import MinimumInputConversion

set_option autoImplicit false
namespace WidthPaper.Corollaries
open ReductionComplete.Normalize
open private WidthPaper.Corollaries.prefixBlock from ConstantDerivativeCorollaries

def MinimumSolver (p : Program) (c : ZMod 2) (P : PathInstance → Prop)
    (a : Nat → Nat) (C d : Nat) : Prop :=
  ∀ x : PathInstance, x.ValidPath → P x →
    ∃ t ≤ C*((objectiveWord x).length+2)^d*2^(2^(a x.width)),
      p.Runs (objectiveWord x) t (costWord (minimum x c))

theorem within_iff_yes (x : PathInstance) (c : ZMod 2) :
    withinBudget x.budget (minimum x c) = true ↔ x.yes c := by
  rw [minimum_le_budget]
  cases h : minimum x c <;> simp [withinBudget]

/-- The supplied optimization algorithm receives no budget. A real ordinary
program removes it on one copy of the original input, computes the exact
optimum, and compares it with the budget parsed from the other copy. -/
theorem optimizer_to_decider {p : Program} {c : ZMod 2} {P : PathInstance → Prop}
    {a : Nat → Nat} {C d : Nat} (solver : MinimumSolver p c P a C d) :
    SolvesTarget (thresholdProgram (dropBudget.then p)) c P a (100+C) (d+1) := by
  intro x valid hp
  obtain ⟨u,hu,U⟩ := drop_budget_actual x
  obtain ⟨t,ht,T⟩ := solver x valid hp
  obtain ⟨v,hv,R⟩ := threshold_original_word _ _ _ _ (U.then T)
  refine ⟨_,within_iff_yes x c,v,?_,R⟩
  let L := x.word.length+2
  let E := 2^(2^(a x.width))
  have posL : 1 ≤ L := by dsimp [L]; omega
  have posE : 1 ≤ E := Nat.pow_pos (by decide)
  have hL : 1 ≤ L^d := Nat.pow_pos (by omega)
  have Lbound : L ≤ L^(d+1)*E := by rw [pow_succ]; calc
    L ≤ L^d*L := Nat.le_mul_of_pos_left L hL
    _ ≤ L^d*L*E := Nat.le_mul_of_pos_right _ posE
  have hd : ((objectiveWord x).length+2)^d ≤ L^(d+1) :=
    (Nat.pow_le_pow_left (Nat.add_le_add_right (objective_length_le x) 2) d).trans
      (Nat.pow_le_pow_right posL (by omega))
  have Tbound : t ≤ C*(L^(d+1)*E) := by
    simpa only [Nat.mul_assoc,E] using ht.trans (Nat.mul_le_mul_right E (Nat.mul_le_mul_left C hd))
  have charge : 15*x.word.length+25+(u+1+t) ≤ 100*L+t := by dsimp [L]; omega
  change v ≤ (100+C)*L^(d+1)*E
  calc
    _ ≤ 100*L+t := hv.trans charge
    _ ≤ 100*(L^(d+1)*E)+C*(L^(d+1)*E) :=
      Nat.add_le_add (Nat.mul_le_mul_left _ Lbound) Tbound
    _ = _ := by ring

def PathHard (c : ZMod 2) (P : PathInstance → Prop) : Prop :=
  ∀ p a C d, Sublinear a → ¬ SolvesTarget p c P a C d

theorem supplied_tree_no_fast {c : ZMod 2} {P : PathInstance → Prop} (h : PathHard c P)
    (p : Program) (a : Nat → Nat) (C d : Nat) (ha : Sublinear a) : ¬ TreeSolver p c P a C d :=
  fun S => h _ _ _ _ ha (tree_solver_to_path S)

theorem minimum_no_fast {c : ZMod 2} {P : PathInstance → Prop} (h : PathHard c P)
    (p : Program) (a : Nat → Nat) (C d : Nat) (ha : Sublinear a) : ¬ MinimumSolver p c P a C d :=
  fun S => h _ _ _ _ ha (optimizer_to_decider S)

def treeObjectiveWord (y : TreeLayout) : Word :=
  listWord (fun p : Nat × Nat => natWord p.1 ++ natWord p.2) y.overrides ++ objectiveWord y.data

def TreeMinimumSolver (p : Program) (c : ZMod 2) (P : PathInstance → Prop)
    (a : Nat → Nat) (C d : Nat) : Prop :=
  ∀ y : TreeLayout, y.Valid → P y.data →
    ∃ t ≤ C*((treeObjectiveWord y).length+2)^d*2^(2^(a y.data.width)),
      p.Runs (treeObjectiveWord y) t (costWord (minimum y.data c))

theorem tree_minimum_to_path {p : Program} {c : ZMod 2} {P : PathInstance → Prop}
    {a : Nat → Nat} {C d : Nat} (solver : TreeMinimumSolver p c P a C d) :
    ∃ q C' d', MinimumSolver q c P a C' d' := by
  refine ⟨(Program.primitive (WidthPaper.Corollaries.prefixBlock (natWord 0)).machine).then p,20+C*3^d,d+1,?_⟩
  intro x valid hp
  obtain ⟨t,ht,R⟩ := solver (asTree x) (path_is_valid_tree x valid) hp
  have bytes : treeObjectiveWord (asTree x) = natWord 0 ++ objectiveWord x := by
    simp [treeObjectiveWord,asTree,listWord]
  rw [bytes] at R ht
  let w := objectiveWord x
  have em := prefix_actual (natWord 0) w
  let E := 2^(2^(a x.width))
  let L := w.length+2
  have posL : 1 ≤ L := by dsimp [L]; omega
  have posE : 1 ≤ E := Nat.pow_pos (by decide)
  have posP : 1 ≤ L^d := Nat.pow_pos (by omega)
  have length0 : (natWord 0).length = 3 := by decide
  have hpow : (3+w.length+2)^d ≤ 3^d * L^d := by
    rw [← Nat.mul_pow]; apply Nat.pow_le_pow_left; dsimp [L]; omega
  rw [List.length_append,length0] at ht
  change t ≤ C*(3+w.length+2)^d*E at ht
  have time := ht.trans (Nat.mul_le_mul_right E (Nat.mul_le_mul_left C hpow))
  have hd : L^d ≤ L^(d+1) := Nat.pow_le_pow_right posL (by omega)
  have delayed : t ≤ (C*3^d)*(L^(d+1)*E) := by
    apply le_trans time
    simpa only [Nat.mul_assoc] using Nat.mul_le_mul_left C (Nat.mul_le_mul_left (3^d) (Nat.mul_le_mul_right E hd))
  have scale : L ≤ L^(d+1)*E := by rw [pow_succ]; calc
    L ≤ L^d*L := Nat.le_mul_of_pos_left L posP
    _ ≤ L^d*L*E := Nat.le_mul_of_pos_right _ posE
  have charge : 6*w.length+2+(2*(natWord 0).length+1)+1 ≤ 20*L := by
    rw [length0]; dsimp [L]; omega
  refine ⟨_,?_,.then em R⟩
  change _ ≤ (20+C*3^d)*L^(d+1)*E
  calc
    _ ≤ 20*(L^(d+1)*E)+(C*3^d)*(L^(d+1)*E) :=
      Nat.add_le_add (charge.trans (Nat.mul_le_mul_left _ scale)) delayed
    _ = _ := by ring

theorem tree_minimum_no_fast {c : ZMod 2} {P : PathInstance → Prop} (h : PathHard c P)
    (p : Program) (a : Nat → Nat) (C d : Nat) (ha : Sublinear a) : ¬ TreeMinimumSolver p c P a C d := by
  intro S
  obtain ⟨q,c',d',Q⟩ := tree_minimum_to_path S
  exact minimum_no_fast h q a c' d' ha Q

theorem positive_variants (hard : CanonicalSATFieldHard) (hnp : NPNotSubsetSUBEXP) (z : Bool)
    (p : Program) (a : Nat → Nat) (C d : Nat) (ha : Sublinear a) :
    let c : ZMod 2 := if z then 0 else 1
    let P := fun x : PathInstance => x.Positive ∧ x.UnitFree
    ¬ TreeSolver p c P a C d ∧ ¬ MinimumSolver p c P a C d ∧ ¬ TreeMinimumSolver p c P a C d := by
  let H : PathHard (if z then 0 else 1) (fun x => x.Positive ∧ x.UnitFree) :=
    fun q b h j hb => positiveNoFast_of_generated_fields hard hnp z q b h j hb
  exact ⟨supplied_tree_no_fast H p a C d ha,minimum_no_fast H p a C d ha,tree_minimum_no_fast H p a C d ha⟩

theorem signed_variants (hard : CanonicalSATFieldHard) (hnp : NPNotSubsetSUBEXP) (z : Bool) (g : Nat)
    (emit : CanonicalSignedRuns z g) (p : Program) (a : Nat → Nat) (C d : Nat) (ha : Sublinear a) :
    let c : ZMod 2 := if z then 0 else 1
    let P := SignedTargetPromise g
    ¬ TreeSolver p c P a C d ∧ ¬ MinimumSolver p c P a C d ∧ ¬ TreeMinimumSolver p c P a C d := by
  let H : PathHard (if z then 0 else 1) (SignedTargetPromise g) :=
    fun q b h j hb => signedNoFast_of_generated_fields hard hnp z g emit q b h j hb
  exact ⟨supplied_tree_no_fast H p a C d ha,minimum_no_fast H p a C d ha,tree_minimum_no_fast H p a C d ha⟩

#print axioms optimizer_to_decider
#print axioms supplied_tree_no_fast
#print axioms minimum_no_fast
#print axioms tree_minimum_to_path
#print axioms tree_minimum_no_fast
#print axioms positive_variants
#print axioms signed_variants
end WidthPaper.Corollaries
