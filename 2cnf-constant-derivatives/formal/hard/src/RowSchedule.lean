import AddressCut
import RegisterNumbering
import LocalWidth
import Mathlib.Data.List.Sort

open CNFTrace CNFCompiler Finset

namespace WidthPaper.FinalEmitter

def rowGate {I : Type} [DecidableEq I] (c : Checked I) : GateClauseIndex c.gates → Nat
  | .inl ⟨j,_⟩ => j.val
  | .inr _ => c.table.length

def eraseWire {I : Type} (v : I ⊕ Fin m) : Register I :=
  Sum.elim Sum.inl (fun j => Sum.inr j.val) v

open private CNFTrace.boundRef from ScheduleTrace in
private theorem lower_scope {I : Type} [DecidableEq I] (g : Gate (Register I)) (j : Fin m)
    (h : ∀ k, Sum.inr k ∈ g.scope → k < j.val) (r : I ⊕ Fin j.val)
    (hr : r ∈ (lowerGate j.val g h).scope) : eraseWire (liftWire j r) ∈ g.scope := by
  have hb (p : Register I) (hp : ∀ k, p = .inr k → k < j.val) :
      eraseWire (liftWire j (CNFTrace.boundRef j.val p hp)) = p := by cases p <;> rfl
  cases g <;> simp only [lowerGate,Gate.scope,notMem_empty,mem_singleton,mem_insert] at hr ⊢
  · exact hr ▸ hb _ _
  · exact hr.elim (fun he => Or.inl (he ▸ hb _ _)) (fun he => Or.inr (he ▸ hb _ _))
  · exact hr.elim (fun he => Or.inl (he ▸ hb _ _)) (fun he => Or.inr (he ▸ hb _ _))

theorem privateUses_scope {I : Type} [DecidableEq I] (g : Gate (Register I)) (v : Nat) :
    v ∈ privateUses g ↔ Sum.inr v ∈ g.scope := by
  have h (r : Register I) : v ∈ privateRefs r ↔ Sum.inr v = r := by cases r <;> simp [privateRefs]
  cases g <;> simp [privateUses,Gate.scope,h]

theorem row_occurrence {I : Type} [DecidableEq I] (c : Checked I)
    (r : GateClauseIndex c.gates) {lit : (I ⊕ Fin c.table.length) × Bool}
    (h : lit ∈ gateCNF c.gates c.out r) :
    match r with
    | .inl ⟨j,_⟩ => eraseWire lit.1 = .inr j.val ∨ eraseWire lit.1 ∈ (c.table.get j).scope
    | .inr _ => eraseWire lit.1 = c.result := by
  classical
  rcases r with ⟨j,row⟩ | ⟨⟩
  · change lit ∈ CNFCompiler.rowClause j (c.gates j) row at h
    unfold CNFCompiler.rowClause at h
    rcases mem_insert.mp h with he | hu
    · exact Or.inl (by rw [he]; rfl)
    · obtain ⟨w,_,rfl⟩ := mem_image.mp hu
      exact Or.inr (lower_scope (c.table.get j) j (c.valid j) w.val w.property)
  · have he : lit = (c.out,true) := mem_singleton.mp h
    change eraseWire lit.1 = c.result
    rw [he]
    change eraseWire (outputRef c.table.length c.result c.resultBound) = c.result
    rcases c with ⟨table,valid,result,hr⟩
    cases result <;> rfl

theorem rowRank_lt_four {W : Type} [DecidableEq W] (g : Gate W) (r : GateRow g) :
    rowRank g r < 4 := by
  have bit (b : Bool) : bitRank b < 2 := by cases b <;> decide
  have binary (a b : W) (u v : Bool) : binaryRank a b u v < 4 := by
    have hu := bit u
    have hv := bit v
    unfold binaryRank
    split <;> omega
  cases g with
  | const => exact Nat.zero_lt_succ _
  | not => exact (bit _).trans (by decide)
  | and | xor => exact binary _ _ _ _

theorem row_key_mono_gate {I : Type} [DecidableEq I] (c : Checked I)
    (a b : GateClauseIndex c.gates) (h : gateClauseRank c a ≤ gateClauseRank c b) :
    rowGate c a ≤ rowGate c b := by
  rcases a with ⟨i,ri⟩ | ⟨⟩ <;> rcases b with ⟨j,rj⟩ | ⟨⟩
  · have hrj := rowRank_lt_four (c.gates j) rj
    change 4*i.val + _ ≤ 4*j.val + _ at h
    change i.val ≤ j.val
    omega
  · exact i.isLt.le
  · have hj := j.isLt
    have hrj := rowRank_lt_four (c.gates j) rj
    change 4*c.table.length ≤ 4*j.val + _ at h
    omega
  · exact le_rfl

theorem order_key_mono {A : Type} [Fintype A] (key : A → Nat) :
    Monotone (key ∘ (orderByKey key).symm) := by
  classical
  intro i j hij
  unfold orderByKey
  let xs := (univ : Finset A).toList.mergeSort fun a b => decide (key a ≤ key b)
  have hx : xs.Sorted (fun a b => key a ≤ key b) := by
    dsimp only [xs]
    simpa only [decide_eq_true_eq] using List.sorted_mergeSort
      (le := fun a b : A => decide (key a ≤ key b))
      (by intro a b c; simp only [decide_eq_true_eq]; exact Nat.le_trans)
      (by intro a b; cases Nat.le_total (key a) (key b) <;> simp_all)
      (univ : Finset A).toList
  letI : IsRefl A (fun a b => key a ≤ key b) := ⟨fun _ => le_rfl⟩
  exact hx.rel_get_of_le hij

#print axioms row_occurrence
#print axioms order_key_mono

end WidthPaper.FinalEmitter
