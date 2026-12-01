import ScheduleNumeralOutput
import ScheduleTruthRows

set_option autoImplicit false

namespace WidthPaper.ReductionComplete.Normalize

open ReadTwo FinalHard.Blocks StackWire

abbrev Scalar := Bool ⊕ Nat

def scalarField : Scalar → Emitter.Field
  | .inl b => .bit b
  | .inr n => Emitter.natField n

def scalarRecord : Scalar → Word
  | .inl b => [false,b]
  | .inr n => true::ordinalField n

def scalarStore (wire out : Word) : Store 12 :=
  fun j => if j = 0 then wire else if j = 8 then out else []

private def emitBitField : Block 12 :=
  (changeOne 8 (.push false)).seq
    (Block.test (fun v => v 0 == some true)
      ((changeOne 8 (.push true)).seq (changeOne 0 .pop))
      ((changeOne 8 (.push false)).seq (changeOne 0 .pop)))

private theorem emitBitField_runs (b : Bool) (tail out : Word) :
    emitBitField.Run (scalarStore (b::tail) out) 7
      (scalarStore tail ((Emitter.Field.bit b).wire.reverse++out)) := by
  let s := scalarStore (b::tail) out
  let q := scalarStore (b::tail) (false::out)
  have A : (changeOne 8 (.push false)).Run s 2 q := by
    have h := changeOne_run (8 : Bank 12) (.push false) s
    have e : put s 8 (StackOp.apply (.push false) (s 8)) = q := by
      funext j
      fin_cases j <;> rfl
    rwa [e] at h
  let z := scalarStore (b::tail) (b::false::out)
  have B : (changeOne 8 (.push b)).Run q 2 z := by
    have h := changeOne_run (8 : Bank 12) (.push b) q
    have e : put q 8 (StackOp.apply (.push b) (q 8)) = z := by
      funext j
      fin_cases j <;> rfl
    rwa [e] at h
  have C : (changeOne 0 .pop).Run z 2 (scalarStore tail (b::false::out)) := by
    have h := changeOne_run (0 : Bank 12) .pop z
    have e : put z 0 (StackOp.apply .pop (z 0)) = scalarStore tail (b::false::out) := by
      funext j
      fin_cases j <;> rfl
    rwa [e] at h
  have h := Block.seq_run B C
  cases b
  · exact Block.seq_run A (Block.test_no (cond := fun v => v 0 == some true)
      (yes := (changeOne 8 (.push true)).seq (changeOne 0 .pop)) rfl h)
  · exact Block.seq_run A (Block.test_yes (cond := fun v => v 0 == some true)
      (no := (changeOne 8 (.push false)).seq (changeOne 0 .pop)) rfl h)

abbrev scalarWork := 12+FinalHard.unaryField.work+2
private def scalarLeft := firstBanks 12 FinalHard.unaryField.work
private def scalarBlank : Store FinalHard.unaryField.work := fun _ => []

private def emitOrdinalField : Block scalarWork :=
  (liftBlock scalarLeft (readTagAt 0 2 3 (by decide) (by decide) (by decide))).seq
    ((appendNumeralField (3 : Bank 12) 8).seq (liftBlock scalarLeft (clear 3)))

private theorem emitOrdinalField_runs (n : Nat) (tail out : Word) :
    ∃ t ≤ 23*n+16*(8*(n+1)^2+2)+11,
      emitOrdinalField.Run (twoStores (scalarStore (ordinalField n++tail) out) scalarBlank) t
        (twoStores (scalarStore tail ((Emitter.natField n).wire.reverse++out)) scalarBlank) := by
  let s := scalarStore (ordinalField n++tail) out
  let a := put (scalarStore tail out) 3 (marks n)
  let new := (Emitter.natField n).wire.reverse++out
  let b := put a 8 new
  have A := readTagAt_runs (0 : Bank 12) 2 3 (by decide) (by decide) (by decide) s (marks n) tail rfl
  simp only [marks_len,marks_rev,show s 3 = [] from rfl,List.append_nil] at A
  have e : put (put s 0 tail) 3 (marks n) = a := by
    funext j
    fin_cases j <;> rfl
  rw [e] at A
  obtain ⟨u,hu,B⟩ := appendNumeralField_runs a 3 8 n rfl
  have B' : (appendNumeralField (3 : Bank 12) 8).Run (twoStores a scalarBlank) u (twoStores b scalarBlank) := B
  have C := clear_run (3 : Bank 12) b
  have fmt : put b 3 [] = scalarStore tail new := by
    funext j
    fin_cases j <;> rfl
  rw [show b 3 = marks n from rfl,marks_len,fmt] at C
  exact ⟨_,by omega,Block.seq_run (lift_first_run scalarBlank A) (Block.seq_run B' (lift_first_run scalarBlank C))⟩

def emitScalarField : Block scalarWork :=
  Block.test (fun v => v (scalarLeft 0) == some true)
    ((changeOne (scalarLeft 0) .pop).seq emitOrdinalField)
    ((changeOne (scalarLeft 0) .pop).seq (liftBlock scalarLeft emitBitField))

theorem emitScalarField_runs (x : Scalar) (out tail : Word) (M : Nat)
    (fit : ∀ n, x = .inr n → n ≤ M) :
    ∃ t ≤ 23*M+16*(8*(M+1)^2+2)+14,
      emitScalarField.Run (twoStores (scalarStore (scalarRecord x++tail) out) scalarBlank) t
        (twoStores (scalarStore tail ((scalarField x).wire.reverse++out)) scalarBlank) := by
  let w := scalarRecord x++tail
  let q := scalarStore w out
  let r := scalarStore w.tail out
  have first := changeOne_run (scalarLeft 0) .pop (twoStores q scalarBlank)
  have y : put q 0 (StackOp.apply .pop (q 0)) = r := by
    funext j
    fin_cases j <;> rfl
  simp only [scalarLeft,twoStores_left,twoStores_put_first,y] at first
  cases x with
  | inl b =>
    have test : (tops (twoStores q scalarBlank) (scalarLeft 0) == some true) = false := by
      change ((twoStores q scalarBlank (scalarLeft 0)).head? == some true) = false
      rw [scalarLeft,twoStores_left]
      rfl
    have run := Block.test_no (cond := fun v => v (scalarLeft 0) == some true)
      (yes := (changeOne (scalarLeft 0) .pop).seq emitOrdinalField) test
      (Block.seq_run first (lift_first_run scalarBlank (emitBitField_runs b tail out)))
    exact ⟨10,by omega,run⟩
  | inr n =>
    have bound := fit n rfl
    have test : (tops (twoStores q scalarBlank) (scalarLeft 0) == some true) = true := by
      change ((twoStores q scalarBlank (scalarLeft 0)).head? == some true) = true
      rw [scalarLeft,twoStores_left]
      rfl
    obtain ⟨u,hu,run⟩ := emitOrdinalField_runs n tail out
    have sq : (n+1)^2 ≤ (M+1)^2 := Nat.pow_le_pow_left (by omega) 2
    have all := Block.test_yes (cond := fun v => v (scalarLeft 0) == some true)
      (no := (changeOne (scalarLeft 0) .pop).seq (liftBlock scalarLeft emitBitField)) test
      (Block.seq_run first run)
    exact ⟨2+u+1,by omega,all⟩

def scalarStream (xs : List Scalar) : Word := xs.flatMap scalarRecord

private def scalarRunning (v : Tops scalarWork) : Bool := nonempty (scalarLeft 0) v

def emitScalarStream : Block scalarWork := Block.loop scalarRunning emitScalarField

theorem emitScalarStream_runs (xs : List Scalar) (out : Word) (M : Nat)
    (fit : ∀ n, .inr n ∈ xs → n ≤ M) :
    ∃ t ≤ (23*M+16*(8*(M+1)^2+2)+15)*xs.length+1,
      emitScalarStream.Run (twoStores (scalarStore (scalarStream xs) out) scalarBlank) t
        (twoStores (scalarStore [] ((Emitter.fieldsWire (xs.map scalarField)).reverse++out)) scalarBlank) := by
  induction xs generalizing out with
  | nil =>
    have done : scalarRunning (tops (twoStores (scalarStore [] out) scalarBlank)) = false := by
      unfold scalarRunning nonempty tops
      rw [scalarLeft,twoStores_left]
      rfl
    simpa only [List.length_nil,Nat.mul_zero,Nat.zero_add,scalarStream,List.flatMap_nil,
      List.map_nil,Emitter.fieldsWire,List.reverse_nil,List.nil_append] using
      (show ∃ t ≤ 1, emitScalarStream.Run (twoStores (scalarStore [] out) scalarBlank) t
        (twoStores (scalarStore [] out) scalarBlank) from ⟨1,le_rfl,Block.loop_done done⟩)
  | cons x xs ih =>
    obtain ⟨u,hu,A⟩ := emitScalarField_runs x out (scalarStream xs) M
      (fun n eq => fit n (eq ▸ List.mem_cons_self))
    obtain ⟨v,hv,B⟩ := ih ((scalarField x).wire.reverse++out)
      (fun n hn => fit n (List.mem_cons_of_mem _ hn))
    have yes : scalarRunning
        (tops (twoStores (scalarStore (scalarRecord x++scalarStream xs) out) scalarBlank)) = true := by
      unfold scalarRunning nonempty tops
      rw [scalarLeft,twoStores_left]
      cases x <;> rfl
    have run := Block.loop_step yes A B
    refine ⟨u+v+1,?_,?_⟩
    · rw [List.length_cons,Nat.mul_succ]
      omega
    · simpa only [emitScalarStream,scalarStream,List.flatMap_cons,List.map_cons,Emitter.fieldsWire,
        List.reverse_append,List.append_assoc] using run

#print axioms emitScalarField_runs
#print axioms emitScalarStream_runs

end WidthPaper.ReductionComplete.Normalize

