import ReadTwoCounter

namespace WidthPaper.ReadTwo.Counter.Increment

open AOracleMachineTime

/-- The initial bit chooses between a copy and an increment. -/
def digits (carry : Bool) : Word → Word
  | [] => []
  | a::xs => sumBit a false carry :: digits (carryBit a false carry) xs

theorem digits_length (xs : Word) (carry : Bool) : (digits carry xs).length = xs.length := by
  induction xs generalizing carry with
  | nil => rfl
  | cons a xs ih => simp [digits,ih]

private theorem digits_core (xs : Word) (carry : Bool) :
    (addCore carry (xs.map (fun a => (a,false)))).result.1 = digits carry xs := by
  induction xs generalizing carry with
  | nil => rfl
  | cons a xs ih => simp [addCore,digits,ih]

private theorem zero_word (xs : Word) : bitsValue (xs.map fun _ => false) = 0 := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    change 0 + 2 * bitsValue (xs.map fun _ => false) = 0
    rw [ih]

theorem digits_value (xs : Word) (carry : Bool) :
    bitsValue (digits carry xs) = (bitsValue xs + carry.toNat) % 2^xs.length := by
  have h := addCore_exact carry (xs.map fun a => (a,false))
  rw [digits_core,List.length_map] at h
  simp only [List.map_map, Function.comp_def, zero_word, Nat.add_zero] at h
  have idmap : (xs.map fun x => x) = xs := List.map_id ..
  rw [idmap] at h
  rw [← h, Nat.add_mul_mod_self_left]
  have lt := bitsValue_lt (digits carry xs)
  rw [digits_length] at lt
  exact (Nat.mod_eq_of_lt lt).symm

private def reg (xs out : Word) (i : Fin 2) : Word := if i.val = 0 then xs else out
private def copyOp (b : Bool) (i : Fin 2) : StackOp := if i.val = 0 then .pop else .push b
private def dropOp (i : Fin 2) : StackOp := if i.val = 0 then .pop else .keep
private def state (carry : Bool) : Fin 3 := if carry then 2 else 1

def first : Machine where
  work := 0
  states := 3
  start := 0
  action q top := do
    let a ← top 0
    if q.val = 0 then return (state a,dropOp)
    else
      let carry := q.val == 2
      return (state (carryBit a false carry),copyOp (sumBit a false carry))

def reverseMachine : Machine where
  work := 0
  states := 1
  start := 0
  action _ top := (top 0).map fun b => (0,copyOp b)

private theorem copied (a b : Bool) (xs out : Word) :
    (fun i => (copyOp b i).apply (reg (a::xs) out i)) = reg xs (b::out) := by
  funext i
  fin_cases i <;> rfl

private theorem dropped (a : Bool) (xs : Word) :
    (fun i => (dropOp i).apply (reg (a::xs) [] i)) = reg xs [] := by
  funext i
  fin_cases i <;> rfl

private theorem first_loop (xs out : Word) (carry : Bool) :
    first.Runs ⟨state carry,reg xs out⟩ (xs.length+1) ((digits carry xs).reverse ++ out) := by
  induction xs generalizing carry out with
  | nil =>
    cases carry <;> exact Machine.Runs.halt (by rfl)
  | cons a xs ih =>
    apply Machine.Runs.next (q := state (carryBit a false carry)) (op := copyOp (sumBit a false carry))
    · cases carry <;> rfl
    · erw [copied a (sumBit a false carry) xs out]
      simpa [digits,List.reverse_cons,List.append_assoc] using ih ((sumBit a false carry)::out) _

private theorem reverse_loop (xs out : Word) :
    reverseMachine.Runs ⟨(0 : Fin 1),reg xs out⟩ (xs.length+1) (xs.reverse ++ out) := by
  induction xs generalizing out with
  | nil => exact Machine.Runs.halt (by rfl)
  | cons a xs ih =>
    apply Machine.Runs.next (q := (0 : Fin 1)) (op := copyOp a)
    · rfl
    · erw [copied a a xs out]
      simpa [List.reverse_cons,List.append_assoc] using ih (a::out)

/-- The output has the same width and endianness as its input counter. -/
theorem increment_run (xs : Word) (carry : Bool) :
    (Program.then (.primitive first) (.primitive reverseMachine)).Runs
      (carry::xs) (2*xs.length+4) (digits carry xs) := by
  have left : (Program.primitive first).Runs (carry::xs) (xs.length+2) (digits carry xs).reverse := by
    apply Program.Runs.primitive
    apply Machine.Runs.next (q := state carry) (op := dropOp)
    · rfl
    · change first.Runs ⟨state carry,fun i => (dropOp i).apply (reg (carry::xs) [] i)⟩ _ _
      erw [dropped carry xs]
      simpa using first_loop xs [] carry
  have right : (Program.primitive reverseMachine).Runs (digits carry xs).reverse
      (xs.length+1) (digits carry xs) := by
    apply Program.Runs.primitive
    simpa [digits_length] using reverse_loop (digits carry xs).reverse []
  convert Program.Runs.then left right using 1
  omega

/-- Increment of a reachable DP price with a sufficient common storage width.
The recorded run is on the same binary machine as the conditional lower bound. -/
theorem reachable_increment (es : List Event) (key : Key) (xs : Word) (carry : Bool)
    (h : (key,bitsValue xs) ∈ run es initial) (width : es.length+1 ≤ xs.length) :
    (Program.then (.primitive first) (.primitive reverseMachine)).Runs
        (carry::xs) (2*xs.length+4) (digits carry xs) ∧
      bitsValue (digits carry xs) = bitsValue xs + carry.toNat := by
  have fits := (prospective_cost_fits _ _ _ h carry).trans_le
    (Nat.pow_le_pow_right (by decide : 0 < 2) width)
  exact ⟨increment_run _ _,(digits_value _ _).trans (Nat.mod_eq_of_lt fits)⟩

#print axioms increment_run
#print axioms reachable_increment
end WidthPaper.ReadTwo.Counter.Increment
