import SchedulePathSerialize
import ScheduleEndpointWrite

set_option autoImplicit false

namespace WidthPaper.ReductionComplete.Normalize

open ReadTwo FinalHard.Blocks StackWire Emitter

private theorem scalarRecord_size (x : Scalar) :
    1 ≤ (scalarRecord x).length := by
  cases x <;> simp [scalarRecord]

private theorem scalarStream_count (xs : List Scalar) : xs.length ≤ (scalarStream xs).length := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    have ha := scalarRecord_size a
    simp only [scalarStream,List.flatMap_cons,List.length_append,List.length_cons] at *
    omega

private theorem scalarStream_capacity (xs : List Scalar) (n : Nat) (h : .inr n ∈ xs) :
    n ≤ (scalarStream xs).length := by
  induction xs with
  | nil => cases h
  | cons a xs ih =>
    simp only [scalarStream,List.flatMap_cons,List.length_append]
    rcases List.mem_cons.mp h with eq | more
    · subst a
      simp only [scalarRecord,List.length_cons,ordinalField_marks,List.length_append,marks_len]
      omega
    · exact (ih more).trans (Nat.le_add_left _ _)

private theorem primitiveOutputGrowth {M : Machine} {s : Frame M} {t : Nat} {out : Word}
    (run : M.Runs s t out) : out.length ≤ (s.stack 1).length+t := by
  induction run with
  | halt => exact Nat.le_succ _
  | @next s q op t out step later ih =>
    have one : ((op 1).apply (s.stack 1)).length ≤ (s.stack 1).length+1 := by
      cases op 1 with
      | keep => exact Nat.le_succ _
      | pop =>
        rw [StackOp.apply,List.length_tail]
        omega
      | push => rfl
    change out.length ≤ ((op 1).apply (s.stack 1)).length+t at ih
    omega

private theorem programOutputGrowth {p : Program} {w out : Word} {t : Nat}
    (run : p.Runs w t out) : out.length ≤ t := by
  induction run with
  | primitive h =>
    simpa only [Machine.initial,Fin.val_one,if_neg (by decide : (1 : Nat) ≠ 0),List.length_nil,Nat.zero_add]
      using primitiveOutputGrowth h
  | «then» _ _ _ b => omega

private theorem scalarBudget_mono {M N p q : Nat} (cap : M ≤ N) (count : p ≤ q) :
    scalarBudget M p ≤ scalarBudget N q := by
  have sq := Nat.pow_le_pow_left (Nat.add_le_add_right cap 1) 2
  exact Nat.add_le_add_right (Nat.mul_le_mul (by
    have a := Nat.mul_le_mul_left 23 cap
    have b := Nat.mul_le_mul_left 16 (Nat.add_le_add_right (Nat.mul_le_mul_left 8 sq) 2)
    omega) count) 1

def serializeProducedLayout (producer : Program) : Machine :=
  flatten (producer.then (.primitive scalarSerializeMachine))

def serializeProducedBudget (T : Nat) : Nat := T+1+(10*scalarBudget T T+5)

theorem serializeProducedBudget_poly {f : Nat → Nat} (h : StepPolynomial f) :
    StepPolynomial (fun L => serializeProducedBudget (f L)) := by
  let c := StepPolynomial.constant
  let n := h.add (c 1)
  let a := ((c 23).mul h).add ((c 16).mul ((((c 8).mul (n.mul n)).add (c 2))))
  have b := (((a.add (c 15)).mul h).add (c 1))
  have whole := (h.add (c 1)).add (((c 10).mul b).add (c 5))
  simpa only [serializeProducedBudget,scalarBudget,pow_two] using whole

/-- Compose the actual producer and serializer as one primitive machine.
The unary-field conversion cost is bounded by the producer's actual
execution time, since each output bit had to be written by that producer. -/
theorem serializeProducedLayout_runs (producer : Program) (w : Word) (x : PathInstance)
    (t T : Nat) (time : t ≤ T) (produce : producer.Runs w t (scalarStream (pathScalars x))) :
    ∃ u ≤ serializeProducedBudget T,
      (serializeProducedLayout producer).Runs ((serializeProducedLayout producer).initial w) u x.word := by
  let fs := pathScalars x
  have stream : (scalarStream fs).length ≤ T := (programOutputGrowth produce).trans time
  obtain ⟨q,hq,run⟩ := scalarSerializeMachine_runs fs T
    (fun n hn => (scalarStream_capacity fs n hn).trans stream)
  rw [pathScalars_exact,pathFields_encode] at run
  obtain ⟨u,hu,one⟩ := flatten_runs (Program.Runs.then produce (.primitive run))
  have k := scalarBudget_mono (M:=T) (N:=T) le_rfl ((scalarStream_count fs).trans stream)
  exact ⟨u,by unfold serializeProducedBudget; omega,one⟩

#print axioms serializeProducedBudget_poly
#print axioms serializeProducedLayout_runs

end WidthPaper.ReductionComplete.Normalize
