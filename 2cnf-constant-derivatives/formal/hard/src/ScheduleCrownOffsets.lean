import ScheduleCrownAffine
import TailWidth

set_option autoImplicit false

namespace WidthPaper.ReductionComplete.Normalize

open FinalHard.Blocks StackWire ReadTwo FinalTail

private abbrev FieldBank := Bank 18
private abbrev offsetScratch : FieldBank := 18
private abbrev OffsetPlan := List (CrownAdd offsetScratch)

def crownOffsetSeed (padded helpers variableCount bits : Nat) : Store 18 :=
  fun j => if j = 0 then marks padded else if j = 1 then marks helpers
    else if j = 2 then marks variableCount else if j = 3 then marks bits else []

private def copies (op : CrownAdd offsetScratch) (n : Nat) : OffsetPlan :=
  List.replicate n op

private def crownOffsetsPlan (zero : Bool) : OffsetPlan :=
  [.literal 4 1 (by decide),
   .literal 7 3 (by decide),
   .literal 9 1 (by decide)] ++
  (if zero then copies (.register 2 4 (by decide) (by decide) (by decide)) 3 else []) ++
  [.register 0 5 (by decide) (by decide) (by decide),
   .register 4 5 (by decide) (by decide) (by decide),
   .register 5 6 (by decide) (by decide) (by decide),
   .register 1 6 (by decide) (by decide) (by decide)] ++
  copies (.register 3 7 (by decide) (by decide) (by decide)) 6 ++
  [.register 1 8 (by decide) (by decide) (by decide),
   .register 1 8 (by decide) (by decide) (by decide),
   .register 2 8 (by decide) (by decide) (by decide)] ++
  (if zero then copies (.register 8 9 (by decide) (by decide) (by decide)) 3 else []) ++
  [.register 6 10 (by decide) (by decide) (by decide),
   .register 7 10 (by decide) (by decide) (by decide),
   .register 10 11 (by decide) (by decide) (by decide),
   .register 9 11 (by decide) (by decide) (by decide),
   .register 11 12 (by decide) (by decide) (by decide),
   .register 7 12 (by decide) (by decide) (by decide),
   .register 8 13 (by decide) (by decide) (by decide),
   .register 7 13 (by decide) (by decide) (by decide),
   .register 7 13 (by decide) (by decide) (by decide)]

def crownOffsetsBlock (zero : Bool) : Block 18 :=
  CrownAdd.planBlock (crownOffsetsPlan zero)

def crownOffsetResult (padded helpers variableCount bits : Nat) (zero : Bool) : Store 18 :=
  let p := payloadSize zero variableCount
  let m := padded+p
  let start := m+helpers
  let r := 3+6*bits
  let k₁ := 2*helpers+variableCount
  let p' := payloadSize zero k₁
  let second := start+r
  let top := second+p'
  fun j => if j = 0 then marks padded else if j = 1 then marks helpers
    else if j = 2 then marks variableCount else if j = 3 then marks bits
    else if j = 4 then marks p else if j = 5 then marks m
    else if j = 6 then marks start else if j = 7 then marks r
    else if j = 8 then marks k₁ else if j = 9 then marks p'
    else if j = 10 then marks second else if j = 11 then marks top
    else if j = 12 then marks (top+r) else if j = 13 then marks (k₁+2*r) else []

set_option maxHeartbeats 3000000 in
private theorem offsets_exact (a m n q : Nat) (zero : Bool) :
    CrownAdd.planFinish (crownOffsetsPlan zero) (crownOffsetSeed a m n q) =
      crownOffsetResult a m n q zero := by
  cases zero <;> funext j <;> fin_cases j <;>
    simp [crownOffsetsPlan,copies,CrownAdd.planFinish,CrownAdd.finish,
      crownOffsetSeed,crownOffsetResult,payloadSize,put,marks_concat] <;>
    (congr 1; omega)

def crownOffsetBudget (M : Nat) : Nat := (6*(2^31*M)+2)*31+1

/-- Produce the sizes and all starting offsets consumed by the two
crown edge writers. Parameters are existing physical unary registers,
including the helper address width. -/
theorem crownOffsetsBlock_runs (a m n q M : Nat) (zero : Bool)
    (cap : max (max a m) (max n q) ≤ M) (empty : 3 ≤ M) :
    ∃ t ≤ crownOffsetBudget M,
      (crownOffsetsBlock zero).Run (crownOffsetSeed a m n q) t (crownOffsetResult a m n q zero) := by
  let s := crownOffsetSeed a m n q
  let p := crownOffsetsPlan zero
  have inv : CrownAdd.keepsMarks s := by
    intro j
    fin_cases j <;> simp [s,crownOffsetSeed]
  have bd : boundedStore s M := by
    have h := (max_le_iff.mp cap)
    have A := max_le_iff.mp h.1
    have B := max_le_iff.mp h.2
    intro j
    fin_cases j <;> simp [s,crownOffsetSeed]
    all_goals first | exact A.1 | exact A.2 | exact B.1 | exact B.2
  have small : ∀ e ∈ p, CrownAdd.literalsAtMost M e := by
    let rule : CrownAdd offsetScratch → Bool := fun e =>
      match e with
      | .literal _ v _ => decide (v ≤ 3)
      | .register .. => true
    have all : p.all rule = true := by cases zero <;> decide
    intro e h
    have accept := List.all_eq_true.mp all e h
    cases e with
    | literal dst v neq =>
      change decide (v ≤ 3) = true at accept
      exact (of_decide_eq_true accept).trans empty
    | register src dst sd sa da => trivial
  have len : p.length ≤ 31 := by cases zero <;> decide
  have t := CrownAdd.planTime_bound p s M bd small
  have ceiling := Nat.mul_le_mul_right M (Nat.pow_le_pow_right (by decide : 1 ≤ 2) len)
  have mult := Nat.mul_le_mul (show 6*(2^p.length*M)+2 ≤ 6*(2^31*M)+2 by omega) len
  have run := CrownAdd.plan_runs p s inv rfl
  rw [show CrownAdd.planFinish p s = crownOffsetResult a m n q zero from offsets_exact a m n q zero] at run
  exact ⟨_,t.trans (Nat.add_le_add_right mult 1),run⟩

#print axioms crownOffsetsBlock_runs

end WidthPaper.ReductionComplete.Normalize

