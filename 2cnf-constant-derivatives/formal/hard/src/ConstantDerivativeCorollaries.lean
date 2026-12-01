import CanonicalMeasuredWidth
import ScheduleCanonicalCase

set_option autoImplicit false
namespace WidthPaper.Corollaries
open FinalHard.Blocks
open ReductionComplete.Normalize
open private WidthPaper.ReductionComplete.Normalize.pushOutput
  WidthPaper.ReductionComplete.Normalize.pushOutput_runs from ScheduleCanonicalCase

/-- A finite rooted tree indexed in topological order: a child normally
has its immediate predecessor as parent; explicitly listed overrides give
all other parent edges. This format admits every topologically ordered tree. -/
structure TreeLayout where
  data : PathInstance
  overrides : List (Nat × Nat)

def TreeLayout.parent (y : TreeLayout) (i : Nat) : Nat :=
  ((y.overrides.lookup i).getD (i-1))

def TreeLayout.wire (y : TreeLayout) : Word :=
  listWord (fun p : Nat × Nat => natWord p.1 ++ natWord p.2) y.overrides ++ y.data.word

def TreeLayout.Touches (y : TreeLayout) (v : Fin y.data.n) (i : Nat) : Prop :=
  ∃ h : i < y.data.bags.length, v ∈ y.data.bags.get ⟨i,h⟩

/-- Walk entirely inside the bags containing a fixed graph vertex. -/
inductive TreeLayout.Walk (y : TreeLayout) (v : Fin y.data.n) : Nat → Nat → Prop
  | here {i} (mem : y.Touches v i) : y.Walk v i i
  | extend {i j k} (walk : y.Walk v i j) (mem : y.Touches v k)
      (edge : (0 < j ∧ y.parent j = k) ∨ (0 < k ∧ y.parent k = j)) : y.Walk v i k

/-- Decreasing parents make a rooted tree (unless the tree is empty).
We check raw edge coverage and induced connectedness, not a numeric bound. -/
def TreeLayout.Valid (y : TreeLayout) : Prop :=
  (∀ i, 0 < i → i < y.data.bags.length → y.parent i < i) ∧
  (∀ v, ∃ i, y.Touches v i) ∧
  (∀ c ∈ y.data.clauses, ∃ i, y.Touches c.1.index i ∧ y.Touches c.2.index i) ∧
  (∀ v i j, y.Touches v i → y.Touches v j → y.Walk v i j)

def asTree (x : PathInstance) : TreeLayout := ⟨x,[]⟩

theorem ordinaryTree_representable (x : PathInstance) (parents : Nat → Nat) :
    ∃ y : TreeLayout, y.data = x ∧
      ∀ i < x.bags.length, y.parent i = parents i := by
  let overrides := (List.range x.bags.length).map fun i => (i, parents i)
  refine ⟨⟨x,overrides⟩,rfl,?_⟩
  intro i hi
  have hlook (xs : List Nat) (hm : i ∈ xs) :
      (xs.map (fun j => (j, parents j))).lookup i = some (parents i) := by
    induction xs with
    | nil => contradiction
    | cons a xs ih =>
      by_cases h : a = i
      · subst a; simp
      · simp only [List.map_cons,List.lookup_cons]
        rw [show (i == a) = false from beq_eq_false_iff_ne.mpr (Ne.symm h)]
        exact ih ((List.mem_cons.mp hm).resolve_left (Ne.symm h))
  rw [TreeLayout.parent,show overrides.lookup i = some (parents i) from hlook _ (List.mem_range.mpr hi)]
  rfl

private theorem ascend {x : PathInstance} {v : Fin x.n} {a b : Nat} (h : a ≤ b)
    (touch : ∀ k, a ≤ k → k ≤ b → (asTree x).Touches v k) :
    (asTree x).Walk v a b := by
  induction b, h using Nat.le_induction with
  | base => exact .here (touch a (by omega) (by omega))
  | succ n h ih =>
    exact .extend (ih (fun k h₁ h₂ => touch k h₁ (by omega)))
      (touch (n+1) (by omega) (by omega)) (Or.inr ⟨by omega,rfl⟩)

private theorem descendFrom {x : PathInstance} {v : Fin x.n} {i a b : Nat} (h : a ≤ b)
    (touch : ∀ k, a ≤ k → k ≤ b → (asTree x).Touches v k)
    (w : (asTree x).Walk v i b) : (asTree x).Walk v i a := by
  induction b, h using Nat.le_induction with
  | base => exact w
  | succ n h ih =>
    exact ih (fun k h₁ h₂ => touch k h₁ (by omega))
      (.extend w (touch n h (by omega)) (Or.inl ⟨by omega,rfl⟩))

theorem path_is_valid_tree (x : PathInstance) (valid : x.ValidPath) : (asTree x).Valid := by
  obtain ⟨V,E,I⟩ := valid
  refine ⟨fun i hi _ => ?_,fun v => ?_,fun c hc => ?_,fun v i j hi hj => ?_⟩
  · change i-1 < i; omega
  · obtain ⟨i,h⟩ := V v; exact ⟨i.val,i.isLt,h⟩
  · obtain ⟨i,h,k⟩ := E c hc; exact ⟨i.val,⟨i.isLt,h⟩,⟨i.isLt,k⟩⟩
  · have fill {a b : Nat} (ha : (asTree x).Touches v a) (hb : (asTree x).Touches v b)
        (k : Nat) (ak : a ≤ k) (kb : k ≤ b) : (asTree x).Touches v k := by
      rcases ha with ⟨ha,va⟩; rcases hb with ⟨hb,vb⟩
      have hk : k < x.bags.length := Nat.lt_of_le_of_lt kb hb
      exact ⟨hk,I v ⟨a,ha⟩ ⟨k,hk⟩ ⟨b,hb⟩ ak kb va vb⟩
    by_cases h : i ≤ j
    · exact ascend h (fill hi hj)
    · exact descendFrom (by omega : j ≤ i) (fill hj hi) (.here hi)

private def prefixBlock (pre : Word) : Block 1 :=
  (ReductionComplete.StackWire.copyForward 0 1 2).seq (WidthPaper.ReductionComplete.Normalize.pushOutput pre)

theorem prefix_actual (pre w : Word) :
    (Program.primitive (prefixBlock pre).machine).Runs w
    (6*w.length+2+(2*pre.length+1)) (pre++w) := by
  let s := ((prefixBlock pre).machine.initial w).stack
  have A := ReductionComplete.StackWire.copyForward_runs (0 : Bank 1) 1 2 (by decide)
    (by decide) (by decide) s (show s 2 = [] from rfl)
  have hin : s 0=w := rfl
  have hout : s 1=[] := rfl
  rw [hin,hout,List.append_nil] at A
  have B := WidthPaper.ReductionComplete.Normalize.pushOutput_runs pre (put s (1 : Bank 1) w)
  simp only [put_here,put_again] at B
  exact .primitive ((Block.seq_run A B).physical)

theorem path_tree_word (x : PathInstance) : (asTree x).wire = natWord 0 ++ x.word := by
  simp [asTree,TreeLayout.wire,listWord]

theorem explicit_tree_input (x : PathInstance) :
    (Program.primitive (prefixBlock (natWord 0)).machine).Runs x.word
      (6*x.word.length+9) (asTree x).wire := by
  have h := prefix_actual (natWord 0) x.word
  rw [path_tree_word]
  exact h

def TreeSolver (p : Program) (c : ZMod 2) (P : PathInstance → Prop)
    (a : Nat → Nat) (C d : Nat) : Prop :=
  ∀ y : TreeLayout, y.Valid → P y.data → ∃ b : Bool, (b = true ↔ y.data.yes c) ∧
    ∃ t ≤ C*(y.wire.length+2)^d*2^(2^(a y.data.width)), p.Runs y.wire t [b]

theorem tree_solver_to_path {p : Program} {c : ZMod 2} {P : PathInstance → Prop}
    {a : Nat → Nat} {C d : Nat} (solver : TreeSolver p c P a C d) :
    SolvesTarget ((Program.primitive (prefixBlock (natWord 0)).machine).then p) c P a
      (20+C*3^d) (d+1) := by
  intro x valid hp
  obtain ⟨b,hb,t,ht,R⟩ := solver (asTree x) (path_is_valid_tree x valid) hp
  refine ⟨b,hb,(6*x.word.length+9)+1+t,?_,.then (explicit_tree_input x) R⟩
  have len : (asTree x).wire.length = 3+x.word.length := by
    rw [path_tree_word,List.length_append]; rfl
  rw [len] at ht
  let L := x.word.length+2
  let E := 2^(2^(a x.width))
  have posL : 1 ≤ L := by dsimp [L]; omega
  have posE : 1 ≤ E := Nat.pow_pos (by decide)
  have Lpow : 1 ≤ L^d := Nat.pow_pos (by omega)
  have hsmall : 3+x.word.length+2 ≤ 3*L := by dsimp [L]; omega
  have hpow := Nat.pow_le_pow_left hsmall d
  rw [Nat.mul_pow] at hpow
  change t ≤ C*(3+x.word.length+2)^d*E at ht
  have th : t ≤ C*(3^d * L^d)*E := ht.trans
    (Nat.mul_le_mul_right E (Nat.mul_le_mul_left C hpow))
  have hg : L ≤ L^(d+1)*E := by rw [pow_succ]; calc
    L ≤ L^d*L := Nat.le_mul_of_pos_left L Lpow
    _ ≤ L^d*L*E := Nat.le_mul_of_pos_right _ posE
  have hx : 6*x.word.length+9+1 ≤ 20*L := by dsimp [L]; omega
  change _ ≤ (20+C*3^d)*L^(d+1)*E
  have hd : L^d ≤ L^(d+1) := Nat.pow_le_pow_right posL (by omega)
  calc
    _ ≤ 20*(L^(d+1)*E) + (C*3^d)*(L^d*E) :=
      Nat.add_le_add (hx.trans (Nat.mul_le_mul_left _ hg)) (by simpa [Nat.mul_assoc] using th)
    _ ≤ 20*(L^(d+1)*E) + (C*3^d)*(L^(d+1)*E) :=
      Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right E hd)) _
    _ = _ := by ring

/-- Exact semantics of the optimizer, including the no-certificate sentinel.
Positive sizes only: S=∅ never witnesses an optimum. -/
def CertCost (x : PathInstance) (c : ZMod 2) (n : Nat) : Prop :=
  ∃ S : Finset (Fin x.n), S.Nonempty ∧ S.card = n ∧ ∀ a, x.derivative S a = c

noncomputable def minimum (x : PathInstance) (c : ZMod 2) : Option Nat := by
  classical
  exact if h : ∃ n, CertCost x c n then some (Nat.find h) else none

theorem minimum_le_budget (x : PathInstance) (c : ZMod 2) :
    x.yes c ↔ ∃ n, minimum x c = some n ∧ n ≤ x.budget := by
  classical
  unfold minimum
  by_cases h : ∃ n, CertCost x c n
  · simp only [dif_pos h,Option.some.injEq]
    constructor
    · rintro ⟨s,hs,hw,ha⟩
      exact ⟨_,rfl,(Nat.find_min' h (show CertCost x c s.card from ⟨s,hs,rfl,ha⟩)).trans hw⟩
    · rintro ⟨n,rfl,hn⟩
      obtain ⟨s,hs,card,ha⟩ := Nat.find_spec h
      exact ⟨s,hs,card.le.trans hn,ha⟩
  · rw [dif_neg h]
    constructor
    · rintro ⟨s,hs,_,ha⟩; exact (h ⟨s.card,s,hs,rfl,ha⟩).elim
    · rintro ⟨n,hn,_⟩; contradiction

theorem none_iff_no_cert (x : PathInstance) (c : ZMod 2) :
    minimum x c = none ↔ ¬ ∃ n, CertCost x c n := by
  classical
  unfold minimum
  split <;> simp_all

theorem minimum_upper (x : PathInstance) (c : ZMod 2) (n : Nat) (v : minimum x c=some n) :
    0 < n ∧ n ≤ x.n := by
  classical
  unfold minimum at v
  split at v
  · rename_i h
    cases v
    obtain ⟨s,hs,card,_⟩ := Nat.find_spec h
    rw [← card]; exact ⟨Finset.card_pos.mpr hs,by simpa using Finset.card_le_univ s⟩
  · contradiction

#print axioms ordinaryTree_representable
#print axioms path_is_valid_tree
#print axioms explicit_tree_input
#print axioms tree_solver_to_path
#print axioms minimum_le_budget
#print axioms none_iff_no_cert
#print axioms minimum_upper
end WidthPaper.Corollaries
